/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"
#include <stdlib.h>
const char *default_pe_dll(const char *s) {
    static const char *const names[] = {"ExitProcess",
                                        "GetStdHandle",
                                        "WriteFile",
                                        "ReadFile",
                                        "CreateFileW",
                                        "CloseHandle",
                                        "GetLastError",
                                        "VirtualAlloc",
                                        "VirtualFree",
                                        "GetCommandLineW",
                                        "GetEnvironmentStringsW",
                                        "FreeEnvironmentStringsW",
                                        "GetSystemTimeAsFileTime",
                                        "QueryPerformanceCounter",
                                        "QueryPerformanceFrequency",
                                        "Sleep",
                                        "GetCurrentProcessId",
                                        "SetFilePointerEx",
                                        "DeleteFileW",
                                        "MoveFileW",
                                        "GetFileSizeEx",
                                        "FlushFileBuffers",
                                        "GetProcessHeap",
                                        "HeapAlloc",
                                        "HeapFree"};
    for (size_t j = 0; j < sizeof names / sizeof *names; j++) {
        if (same(names[j], s)) {
            return "kernel32.dll";
        }
    }
    return "msvcrt.dll";
}
static int symbol_order(const void *a, const void *b) {
    const Name *x = *(void *const *)a, *y = *(void *const *)b;
    return strcmp(x->text, y->text);
}
static int reloc_order(const void *a, const void *b) {
    const Reloc *x = *(void *const *)a, *y = *(void *const *)b;
    return x->slot < y->slot ? -1 : x->slot > y->slot;
}
static Bytes relocations(Image *im) {
    Context *c = im->c;
    Bytes b = {0};
    if (im->relocs.len) {
        qsort(im->relocs.data, im->relocs.len, sizeof(void *), reloc_order);
    }
    for (size_t j = 0; j < im->relocs.len;) {
        Reloc *v = im->relocs.data[j];
        size_t page = v->slot & ~(size_t)(PE_RELOC_PAGE - 1), base = b.len;
        put_le(c, &b, page, 4);
        put_le(c, &b, 0, 4);
        while (j < im->relocs.len) {
            v = im->relocs.data[j];
            if (v->slot - page >= PE_RELOC_PAGE) {
                break;
            }
            put_le(c, &b, (PE_REL_DIR64 << 12) + (v->slot - page), 2);
            j++;
        }
        if (b.len % 4) {
            put_le(c, &b, 0, 2);
        }
        le(b.data + base + 4, b.len - base, 4);
    }
    if (!b.len) {
        put_le(c, &b, 0, 4);
        put_le(c, &b, 8, 4);
    }
    return b;
}
static void exports(Image *im) {
    size_t n = im->exports.len;
    if (!n) {
        return;
    }
    if (n > UINT16_MAX) {
        fail(im->c, NULL, "too many PE exports");
    }
    qsort(im->exports.data, n, sizeof(void *), symbol_order);
    unsigned char *p = im->file.data, *d = p + im->edata;
    size_t eat = im->edata + 40, names = eat + 4 * n, ord = names + 4 * n, pos = ord + 2 * n;
    le(d + 12, pos, 4);
    le(d + 16, 1, 4);
    le(d + 20, n, 4);
    le(d + 24, n, 4);
    le(d + 28, eat, 4);
    le(d + 32, names, 4);
    le(d + 36, ord, 4);
    const char *s = format(im->c, "%s.dll", im->base_name);
    memcpy(p + pos, s, strlen(s) + 1);
    pos += strlen(s) + 1;
    for (size_t j = 0; j < n; j++) {
        Name *v = im->exports.data[j];
        le(p + eat + j * 4, v->rva, 4);
        le(p + names + j * 4, pos, 4);
        le(p + ord + j * 2, j, 2);
        memcpy(p + pos, v->text, strlen(v->text) + 1);
        pos += strlen(v->text) + 1;
    }
}
static void imports(Image *im) {
    unsigned char *p = im->file.data;
    size_t pos = im->idata + 20 * (im->imports.len + 1);
    for (size_t j = 0; j < im->imports.len; j++) {
        Name *n = im->imports.data[j];
        const char *lib = n->contract->text;
        unsigned char *d = p + im->idata + j * 20;
        size_t lookup = align_size(im->c, pos, 8);
        pos = lookup + 16;
        le(d, lookup, 4);
        le(d + 12, pos, 4);
        le(d + 16, n->rva, 4);
        memcpy(p + pos, lib, strlen(lib) + 1);
        pos = align_size(im->c, pos + strlen(lib) + 1, 2);
        le(p + lookup, pos, 8);
        le(p + n->rva, pos, 8);
        memcpy(p + pos + 2, n->text, strlen(n->text) + 1);
        pos += strlen(n->text) + 3;
    }
}
static void section(unsigned char *p, const char *s, size_t rva, size_t size, size_t raw,
                    unsigned flags) {
    memcpy(p, s, strlen(s));
    le(p + 8, size, 4);
    le(p + 12, rva, 4);
    le(p + 16, raw, 4);
    le(p + 20, rva, 4);
    le(p + 36, flags, 4);
}
static void directory(unsigned char *p, size_t j, size_t rva, size_t n) {
    if (n) {
        le(p + 112 + j * 8, rva, 4);
        le(p + 116 + j * 8, n, 4);
    }
}
void pe(Image *im) {
    Context *c = im->c;
    Bytes b = relocations(im);
    im->relsize = b.len;
    size_t size = align_size(c, add_size(c, im->reloc, b.len), PE_SECTION_ALIGNMENT);
    if (size > INT32_MAX) {
        fail(c, NULL, "PE size overflow");
    }
    unsigned char *file = im->file.data = alloc_array(c, size, 1);
    im->file.len = size;
    im->machine = PE_DOS_STUB_SIZE + 4;
    memcpy(file, "MZ", 2);
    le(file + 60, PE_DOS_STUB_SIZE, 4);
    memcpy(file + PE_DOS_STUB_SIZE, "PE", 2);
    unsigned char *coff = file + im->machine, *p = coff + 20, *s = p + PE_OPT_SIZE;
    le(coff, PE_MACHINE_AMD64, 2);
    le(coff + 2, 4, 2);
    le(coff + 16, PE_OPT_SIZE, 2);
    le(coff + 18, PE_FILE_EXEC | PE_FILE_LARGE_ADDR | (im->shared ? PE_FILE_DLL : 0), 2);
    le(p, PE_OPT_MAGIC_64, 2);
    le(p + 4, im->ro - im->text, 4);
    le(p + 8, size - im->ro, 4);
    le(p + 12, im->bss, 4);
    le(p + 16, im->entry, 4);
    le(p + 20, im->text, 4);
    le(p + 24, im->base, 8);
    le(p + 32, PE_SECTION_ALIGNMENT, 4);
    le(p + 36, PE_SECTION_ALIGNMENT, 4);
    le(p + 40, PE_MIN_VERSION, 2);
    le(p + 48, PE_MIN_VERSION, 2);
    le(p + 56, size, 4);
    le(p + 60, PE_SECTION_ALIGNMENT, 4);
    le(p + 68, PE_SUBSYSTEM_CUI, 2);
    le(p + 70, PE_DLL_DYNAMIC_BASE | PE_DLL_NX_COMPAT | PE_DLL_HIGH_ENTROPY, 2);
    le(p + 72, PE_STACK_RESERVE, 8);
    le(p + 80, PE_SECTION_ALIGNMENT, 8);
    le(p + 88, PE_HEAP_RESERVE, 8);
    le(p + 96, PE_SECTION_ALIGNMENT, 8);
    le(p + 108, PE_DIR_COUNT, 4);
    directory(p, PE_DIR_EXPORT, im->edata, im->esize);
    directory(p, PE_DIR_IMPORT, im->idata, im->isize);
    directory(p, PE_DIR_BASERELOC, im->reloc, b.len);
    directory(p, PE_DIR_IAT, im->iat, 16 * im->imports.len);
    section(s, ".text", im->text, im->length, im->ro - im->text, PE_SCN_TEXT);
    section(s + 40, ".rdata", im->ro, im->rsize, im->data - im->ro, PE_SCN_RDATA);
    section(s + 80, ".data", im->data, im->dsize + im->bss,
            align_size(c, im->dsize, PE_SECTION_ALIGNMENT), PE_SCN_DATA);
    section(s + 120, ".reloc", im->reloc, b.len, size - im->reloc, PE_SCN_RELOC);
    exports(im);
    imports(im);
    memcpy(file + im->reloc, b.data, b.len);
    init_data(im);
}
