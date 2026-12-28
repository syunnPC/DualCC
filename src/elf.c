/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"

enum { SH_NULL, SH_TEXT, SH_RODATA, SH_DATA, SH_BSS, SH_DYNSTR, SH_DYNSYM, SH_HASH, SH_DYNAMIC };
typedef struct {
    unsigned char *file;
    size_t ph, sh;
    uint64_t base;
    Context *c;
    Bytes names, headers;
} Elf;
static void program(Elf *e, uint32_t type, unsigned flags, size_t offset, size_t files,
                    size_t memory, size_t align) {
    unsigned char *p = e->file + ELF_EHDR_SIZE + ELF_PHDR_SIZE * e->ph++;
    le(p, type, 4);
    le(p + 4, flags, 4);
    le(p + 8, offset, 8);
    le(p + 16, type == ELF_PT_GNU_STACK ? 0 : e->base + offset, 8);
    le(p + 24, get_le(p + 16, 8), 8);
    le(p + 32, files, 8);
    le(p + 40, memory, 8);
    le(p + 48, align, 8);
}
static void section(Elf *e, const char *s, unsigned type, unsigned flags, size_t off, size_t size,
                    size_t align, unsigned link, size_t entsize) {
    unsigned char p[ELF_SHDR_SIZE] = {0};
    le(p, e->names.len, 4);
    put_bytes(e->c, &e->names, s, strlen(s) + 1);
    le(p + 4, type, 4);
    le(p + 8, flags, 8);
    le(p + 16, flags ? e->base + off : 0, 8);
    le(p + 24, off, 8);
    le(p + 32, size, 8);
    le(p + 40, link, 4);
    le(p + 44, type == ELF_SHT_DYNSYM, 4);
    le(p + 48, align, 8);
    le(p + 56, entsize, 8);
    put_bytes(e->c, &e->headers, p, sizeof p);
    e->sh++;
}
static void sections(Image *im, Elf *e, size_t strings) {
    unsigned ro = ELF_SHF_ALLOC, rw = ro | ELF_SHF_WRITE;
    size_t prefix = im->shared ? ELF_DYNAMIC_SIZE : 0;
    size_t data = align_size(im->c, im->data + prefix, im->data_align);
    size_t bss = align_size(im->c, strings, im->bss_align);
    section(e, ".text", ELF_SHT_PROGBITS, ro | ELF_SHF_EXECINSTR, im->text, im->length, 4, 0, 0);
    section(e, ".rodata", ELF_SHT_PROGBITS, ro, im->ro,
            im->dynstr ? im->dynstr - im->ro : im->rsize, im->ro_align, 0, 0);
    section(e, ".data", ELF_SHT_PROGBITS, rw, data, strings - data, im->data_align, 0, 0);
    section(e, ".bss", ELF_SHT_NOBITS, rw, bss, strings + im->bss - bss, im->bss_align, 0, 0);
    if (im->shared) {
        size_t count = im->exports.len + 1;
        section(e, ".dynstr", ELF_SHT_STRTAB, ro, im->dynstr, im->strsize, 1, 0, 0);
        section(e, ".dynsym", ELF_SHT_DYNSYM, ro, im->dynsym, ELF_SYMBOL_SIZE * count, 8, SH_DYNSTR,
                ELF_SYMBOL_SIZE);
        section(e, ".hash", ELF_SHT_HASH, ro, im->hash, 12 + 4 * count, 4, SH_DYNSYM, 4);
        section(e, ".dynamic", ELF_SHT_DYNAMIC, rw, im->dynamic, ELF_DYNAMIC_SIZE, 8, SH_DYNSTR,
                ELF_DYNAMIC_ENTRY_SIZE);
    }
    size_t name_header = e->headers.len;
    section(e, ".shstrtab", ELF_SHT_STRTAB, 0, strings, 0, 1, 0, 0);
    le(e->headers.data + name_header + 32, e->names.len, 8);
}
static void dynamic(Image *im, Elf *e) {
    unsigned char *p = e->file, *str = p + im->dynstr, *hash = p + im->hash;
    size_t count = im->exports.len + 1, off = 1;
    le(hash, 1, 4);
    le(hash + 4, count, 4);
    le(hash + 8, count > 1, 4);
    for (size_t j = 1; j < count; j++) {
        Name *n = im->exports.data[j - 1];
        unsigned char *sym = p + im->dynsym + ELF_SYMBOL_SIZE * j;
        le(sym, off, 4);
        sym[4] = (ELF_STB_GLOBAL << 4) | (n->fn ? ELF_STT_FUNC : ELF_STT_OBJECT);
        le(sym + 6,
           n->fn                           ? SH_TEXT
           : n->rva < im->data             ? SH_RODATA
           : n->rva < im->data + im->dsize ? SH_DATA
                                           : SH_BSS,
           2);
        le(sym + 8, n->rva, 8);
        le(sym + 16, n->size, 8);
        size_t len = strlen(n->text) + 1;
        memcpy(str + off, n->text, len);
        off += len;
        if (j + 1 < count) {
            le(hash + 12 + 4 * j, j + 1, 4);
        }
    }
    const char *soname = format(im->c, "lib%s.so", im->base_name);
    memcpy(str + off, soname, strlen(soname) + 1);
    const size_t tags[][2] = {{ELF_DT_HASH, im->hash},          {ELF_DT_STRTAB, im->dynstr},
                              {ELF_DT_SYMTAB, im->dynsym},      {ELF_DT_STRSZ, im->strsize},
                              {ELF_DT_SYMENT, ELF_SYMBOL_SIZE}, {ELF_DT_SONAME, off},
                              {ELF_DT_INIT, im->start->rva},    {ELF_DT_NULL, 0}};
    _Static_assert(sizeof tags / sizeof *tags == ELF_DYNAMIC_ENTRIES, "dynamic layout mismatch");
    for (size_t j = 0; j < ELF_DYNAMIC_ENTRIES; j++) {
        le(p + im->dynamic + ELF_DYNAMIC_ENTRY_SIZE * j, tags[j][0], 8);
        le(p + im->dynamic + ELF_DYNAMIC_ENTRY_SIZE * j + 8, tags[j][1], 8);
    }
    program(e, ELF_PT_DYNAMIC, ELF_PF_R | ELF_PF_W, im->dynamic, ELF_DYNAMIC_SIZE, ELF_DYNAMIC_SIZE,
            8);
}
void elf(Image *im) {
    Context *c = im->c;
    size_t np = im->shared ? 6 : 5;
    Elf e = {.c = c, .base = im->base, .sh = 1};
    put_le(c, &e.names, 0, 1);
    size_t strings = add_size(c, im->data, im->dsize);
    sections(im, &e, strings);
    size_t sh = align_size(c, add_size(c, strings, e.names.len), 8);
    im->file.len = add_size(c, sh, mul_size(c, e.sh, ELF_SHDR_SIZE));
    unsigned char *p = e.file = im->file.data = alloc_array(c, im->file.len, 1);
    memcpy(p + strings, e.names.data, e.names.len);
    memcpy(p + sh + ELF_SHDR_SIZE, e.headers.data, e.headers.len);
    im->machine = 18;
    memcpy(p, "\177ELF\2\1\1", 7);
    le(p + 16, im->biased ? ELF_ET_DYN : ELF_ET_EXEC, 2);
    le(p + 18, ELF_EM_X86_64, 2);
    le(p + 20, 1, 4);
    le(p + 24, im->shared ? 0 : im->base + im->entry, 8);
    le(p + 32, ELF_EHDR_SIZE, 8);
    le(p + 40, sh, 8);
    le(p + 52, ELF_EHDR_SIZE, 2);
    le(p + 54, ELF_PHDR_SIZE, 2);
    le(p + 56, np, 2);
    le(p + 58, ELF_SHDR_SIZE, 2);
    le(p + 60, e.sh, 2);
    le(p + 62, e.sh - 1, 2);
    size_t headers = ELF_EHDR_SIZE + np * ELF_PHDR_SIZE;
    program(&e, ELF_PT_LOAD, ELF_PF_R, 0, headers, headers, ELF_SEGMENT_ALIGNMENT);
    program(&e, ELF_PT_LOAD, ELF_PF_R | ELF_PF_X, im->text, im->length, im->length,
            ELF_SEGMENT_ALIGNMENT);
    program(&e, ELF_PT_LOAD, ELF_PF_R, im->ro, im->rsize, im->rsize, ELF_SEGMENT_ALIGNMENT);
    program(&e, ELF_PT_LOAD, ELF_PF_R | ELF_PF_W, im->data, im->dsize, im->dsize + im->bss,
            ELF_SEGMENT_ALIGNMENT);
    if (im->shared) {
        dynamic(im, &e);
    }
    program(&e, ELF_PT_GNU_STACK, ELF_PF_R | ELF_PF_W, 0, 0, 0, STACK_ALIGNMENT);
    init_data(im);
}
