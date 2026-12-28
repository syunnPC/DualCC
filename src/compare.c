/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"
static void verify(Image *im, bool ok) {
    if (!ok) {
        fail(im->c, NULL, "image verification failed");
    }
}
static void check_name(Image *im, Bytes file, uint64_t off, const char *text) {
    size_t len = strlen(text) + 1;
    verify(im, off <= file.len && len <= file.len - off && !memcmp(file.data + off, text, len));
}
static void inspect(Image *im, Bytes f, bool arm) {
    unsigned char *p = f.data;
    verify(im, f.len == im->file.len && f.len >= PE_SECTION_ALIGNMENT);
    if (im->win) {
        verify(im, !memcmp(p, "MZ", 2) && get_le(p + 60, 4) == PE_DOS_STUB_SIZE &&
                       !memcmp(p + PE_DOS_STUB_SIZE, "PE\0\0", 4));
        verify(im,
               get_le(p + PE_DOS_STUB_SIZE + 4, 2) == (arm ? PE_MACHINE_ARM64 : PE_MACHINE_AMD64));
        unsigned char *o = p + PE_DOS_STUB_SIZE + 24, *s = o + PE_OPT_SIZE;
        verify(im, get_le(o, 2) == PE_OPT_MAGIC_64 && get_le(o + 16, 4) == im->entry &&
                       get_le(o + 112 + PE_DIR_EXCEPTION * 8, 8) == 0);
        size_t dirs[][3] = {{im->edata, im->esize, PE_DIR_EXPORT},
                            {im->idata, im->isize, PE_DIR_IMPORT},
                            {im->reloc, im->relsize, PE_DIR_BASERELOC},
                            {im->iat, im->imports.len * 16, PE_DIR_IAT}};
        for (size_t j = 0; j < sizeof dirs / sizeof *dirs; j++) {
            size_t idx = dirs[j][2];
            unsigned char *d = o + 112 + 8 * idx;
            verify(im,
                   get_le(d + 4, 4) == dirs[j][1] && get_le(d, 4) == (dirs[j][1] ? dirs[j][0] : 0));
        }
        verify(im, get_le(s + 12, 4) == im->text && get_le(s + 20, 4) == im->text &&
                       get_le(s + 8, 4) == im->length);
        static const unsigned flags[] = {PE_SCN_TEXT, PE_SCN_RDATA, PE_SCN_DATA, PE_SCN_RELOC};
        for (size_t j = 0; j < 4; j++) {
            verify(im, get_le(s + j * 40 + 36, 4) == flags[j]);
        }
        for (size_t j = 0; j < im->exports.len; j++) {
            Name *n = im->exports.data[j];
            verify(im, get_le(p + im->edata + 40 + 4 * j, 4) == n->rva);
            size_t names = im->edata + 40 + 4 * im->exports.len;
            check_name(im, f, get_le(p + names + 4 * j, 4), n->text);
            verify(im, get_le(p + names + 4 * im->exports.len + 2 * j, 2) == j);
        }
        for (size_t j = 0; j < im->imports.len; j++) {
            Name *n = im->imports.data[j];
            unsigned char *desc = p + im->idata + j * 20;
            uint64_t lookup = get_le(desc, 4);
            verify(im, lookup <= f.len - 16 && get_le(desc + 16, 4) == n->rva);
            check_name(im, f, get_le(desc + 12, 4), n->contract->text);
            uint64_t hint = get_le(p + lookup, 8);
            verify(im, hint <= f.len - 2 && hint == get_le(p + n->rva, 8));
            check_name(im, f, hint + 2, n->text);
        }
        size_t off = 0, index = 0;
        while (off < im->relsize) {
            verify(im, im->relsize - off >= 8);
            unsigned char *r = p + im->reloc + off;
            size_t page = get_le(r, 4), len = get_le(r + 4, 4);
            verify(im,
                   !(page % PE_RELOC_PAGE) && len >= 8 && len <= im->relsize - off && !(len % 4));
            for (size_t j = 8; j < len; j += 2) {
                unsigned entry = (unsigned)get_le(r + j, 2);
                if (!entry) {
                    continue;
                }
                verify(im, index < im->relocs.len && (entry >> 12) == PE_REL_DIR64);
                Reloc *v = im->relocs.data[index++];
                verify(im, v->slot == page + (entry & (PE_RELOC_PAGE - 1)) &&
                               get_le(p + v->slot, 8) == im->base + v->target);
            }
            off += len;
        }
        verify(im, index == im->relocs.len);
    } else {
        verify(im, !memcmp(p, "\177ELF\2\1\1", 7) &&
                       get_le(p + 18, 2) == (arm ? ELF_EM_AARCH64 : ELF_EM_X86_64));
        verify(im, get_le(p + 24, 8) == (im->shared ? 0 : im->base + im->entry) &&
                       get_le(p + 32, 8) == ELF_EHDR_SIZE);
        static const unsigned flags[] = {ELF_PF_R, ELF_PF_R | ELF_PF_X, ELF_PF_R,
                                         ELF_PF_R | ELF_PF_W};
        size_t offsets[] = {0, im->text, im->ro, im->data};
        for (size_t j = 0; j < 4; j++) {
            unsigned char *h = p + ELF_EHDR_SIZE + ELF_PHDR_SIZE * j;
            verify(im, get_le(h, 4) == ELF_PT_LOAD && get_le(h + 4, 4) == flags[j] &&
                           get_le(h + 8, 8) == offsets[j] &&
                           get_le(h + 16, 8) == im->base + offsets[j] &&
                           get_le(h + 48, 8) == ELF_SEGMENT_ALIGNMENT);
        }
        verify(im, get_le(p + 16, 2) == (im->biased ? ELF_ET_DYN : ELF_ET_EXEC) &&
                       get_le(p + 56, 2) == (im->shared ? 6 : 5));
        unsigned char *stack = p + ELF_EHDR_SIZE + (im->shared ? 5 : 4) * ELF_PHDR_SIZE;
        verify(im, get_le(stack, 4) == ELF_PT_GNU_STACK &&
                       get_le(stack + 4, 4) == (ELF_PF_R | ELF_PF_W));
        verify(im, get_le(p + 152, 8) == im->length && get_le(p + 160, 8) == im->length);
        verify(im, get_le(p + 264, 8) == im->dsize && get_le(p + 272, 8) == im->dsize + im->bss);
        if (im->shared) {
            verify(im, get_le(p + 288, 4) == ELF_PT_DYNAMIC && get_le(p + 296, 8) == im->dynamic);
            verify(im, get_le(p + im->dynamic + 8, 8) == im->hash &&
                           get_le(p + im->dynamic + 24, 8) == im->dynstr &&
                           get_le(p + im->dynamic + 40, 8) == im->dynsym);
            verify(im, get_le(p + im->dynamic + 96, 8) == ELF_DT_INIT &&
                           get_le(p + im->dynamic + 104, 8) == im->start->rva);
        }
        for (size_t j = 0; j < im->exports.len; j++) {
            Name *n = im->exports.data[j];
            unsigned char *symbol = p + im->dynsym + ELF_SYMBOL_SIZE * (j + 1);
            verify(im, get_le(symbol + 8, 8) == n->rva && get_le(symbol + 16, 8) == n->size &&
                           symbol[4] ==
                               ((ELF_STB_GLOBAL << 4) | (n->fn ? ELF_STT_FUNC : ELF_STT_OBJECT)));
            check_name(im, f, im->dynstr + get_le(symbol, 4), n->text);
        }
    }
    verify(im, !memcmp(p + im->text, im->file.data + im->text, im->length));
}
void compare(Image *im, Bytes x, Bytes a) {
    inspect(im, x, false);
    verify(im, !memcmp(x.data, im->file.data, x.len));
    inspect(im, a, true);
    for (size_t j = 0; j < x.len; j++) {
        if ((j < im->machine || j >= im->machine + 2) && x.data[j] != a.data[j]) {
            fail(im->c, NULL, "non-machine difference at %zu", j);
        }
    }
}
void publish(Image *im) {
    Context *c = im->c;
    Driver *d = im->d;
    const char *dir = d->output ? d->output : format(c, "out/%s", d->target);
    const char *base = format(c, "%s%s%s", !im->win && im->shared ? "lib" : "", im->base_name,
                              im->win      ? (im->shared ? ".dll" : ".exe")
                              : im->shared ? ".so"
                                           : "");
    const char *path[2], *tmp[2];
    for (size_t j = 0; j < 2; j++) {
        const char *sub = format(c, "%s/%s", dir, j ? "arm64" : "amd64");
        directories(c, sub);
        path[j] = format(c, "%s/%s", sub, base);
        no_alias(c, d, path[j]);
        if (j) {
            le(im->file.data + im->machine, im->win ? PE_MACHINE_ARM64 : ELF_EM_AARCH64, 2);
        }
        tmp[j] = stage_file(c, path[j], im->file);
    }
    le(im->file.data + im->machine, im->win ? PE_MACHINE_AMD64 : ELF_EM_X86_64, 2);
    Bytes x = read_file(c, tmp[0]), a = read_file(c, tmp[1]);
    compare(im, x, a);
    if (d->report) {
        report(im, dir);
    }
    for (size_t j = 0; j < 2; j++) {
        if (!im->win && !im->shared) {
            executable(c, tmp[j]);
        }
    }
}
