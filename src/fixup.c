/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/layout.h"
#include "encoding.h"
static size_t place(Context *c, size_t *pos, size_t size, size_t align) {
    size_t start = align_size(c, *pos, align);
    *pos = add_size(c, start, size);
    return start;
}
void layout_data(Image *im) {
    Context *c = im->c;
    Module *m = im->m;
    size_t page = im->win ? PE_SECTION_ALIGNMENT : ELF_SEGMENT_ALIGNMENT;
    im->ro_align = im->data_align = im->bss_align = 1;
    im->ro = align_size(c, add_size(c, im->text, im->length), page);
    size_t r = im->ro;
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        Global *g = n->global;
        if (!g) {
            continue;
        }
        size_t *alignment = same(g->section, "r")    ? &im->ro_align
                            : same(g->section, "rw") ? &im->data_align
                                                     : &im->bss_align;
        if (*alignment < g->align) {
            *alignment = g->align;
        }
        if (same(g->section, "r")) {
            n->rva = place(c, &r, g->size, g->align);
            n->size = g->size;
        }
    }
    if (!im->win && im->biased) {
        im->fixups = place(c, &r, mul_size(c, im->relocs.len, 16), 8);
        if (im->relocs.len && im->ro_align < 8) {
            im->ro_align = 8;
        }
    }
    if (!im->win && im->shared) {
        size_t count = add_size(c, im->exports.len, 1);
        im->strsize = add_size(c, strlen(im->base_name), 8);
        for (size_t j = 0; j < im->exports.len; j++) {
            Name *n = im->exports.data[j];
            im->strsize = add_size(c, im->strsize, strlen(n->text) + 1);
        }
        if (im->strsize > UINT32_MAX || count > UINT32_MAX) {
            fail(c, NULL, "ELF symbol table overflow");
        }
        im->dynstr = place(c, &r, im->strsize, 1);
        im->dynsym = place(c, &r, mul_size(c, count, ELF_SYMBOL_SIZE), 8);
        im->hash = place(c, &r, add_size(c, 12, mul_size(c, count, 4)), 4);
    }
    if (im->win) {
        im->edata = align_size(c, r, 8);
        r = im->edata;
        if (im->exports.len) {
            place(c, &r, add_size(c, 40, mul_size(c, im->exports.len, 10)), 1);
            place(c, &r, strlen(im->base_name) + 5, 1);
            for (size_t j = 0; j < im->exports.len; j++) {
                Name *n = im->exports.data[j];
                place(c, &r, strlen(n->text) + 1, 1);
            }
        }
        im->esize = r - im->edata;
        im->idata = align_size(c, r, 8);
        r = im->idata;
        if (im->imports.len) {
            place(c, &r, mul_size(c, im->imports.len + 1, 20), 1);
            for (size_t j = 0; j < im->imports.len; j++) {
                Name *n = im->imports.data[j];
                place(c, &r, 16, 8);
                place(c, &r, strlen(n->contract->text) + 1, 1);
                place(c, &r, strlen(n->text) + 3, 2);
            }
        }
        im->isize = r - im->idata;
    }
    im->rsize = r == im->ro ? 1 : r - im->ro;
    im->data = align_size(c, add_size(c, im->ro, im->rsize), page);
    size_t d = im->data;
    if (im->shared && !im->win) {
        im->dynamic = place(c, &d, ELF_DYNAMIC_SIZE, 8);
        d = align_size(c, d, im->data_align);
    }
    if (im->win) {
        im->iat = d;
        for (size_t j = 0; j < im->imports.len; j++) {
            Name *n = im->imports.data[j];
            n->rva = place(c, &d, 16, 8);
            n->size = 8;
        }
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        Global *g = n->global;
        if (g && same(g->section, "rw")) {
            n->rva = place(c, &d, g->size, g->align);
            n->size = g->size;
        }
    }
    if (d == im->data) {
        d++;
    }
    im->dsize = d - im->data;
    if (!im->win) {
        d = align_size(c, d, im->bss_align);
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        Global *g = n->global;
        if (g && same(g->section, "bss")) {
            n->rva = place(c, &d, g->size, g->align);
            n->size = g->size;
        }
    }
    im->bss = d - im->data - im->dsize;
    im->reloc = align_size(c, d, page);
    if (im->win && im->reloc > INT32_MAX) {
        fail(c, NULL, "PE image exceeds loader limits");
    }
    size_t k = 0;
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        Global *g = n->global;
        if (!g) {
            continue;
        }
        for (size_t z = 0; z < g->fixes.len; z++) {
            Fix *fix = g->fixes.data[z];
            Reloc *rel = im->relocs.data[k++];
            rel->slot = n->rva + fix->offset;
            rel->target = fix->name->rva + fix->addend;
            if (fix->name->contract && !fix->name->special) {
                fail(c, NULL, "static address of imported symbol %s", fix->name->text);
            }
        }
    }
}
void init_data(Image *im) {
    unsigned char *p = im->file.data;
    for (size_t j = 0; j < im->m->names.len; j++) {
        Name *n = im->m->names.data[j];
        Global *g = n->global;
        if (g && g->init.len) {
            memcpy(p + n->rva, g->init.data, g->init.len);
        }
    }
    for (size_t j = 0; j < im->relocs.len; j++) {
        Reloc *r = im->relocs.data[j];
        if (!im->win && im->biased) {
            le(p + im->fixups + 16 * j, r->slot, 8);
            le(p + im->fixups + 16 * j + 8, r->target, 8);
        } else {
            le(p + r->slot, im->base + r->target, 8);
        }
    }
}
static void relocate(Code *c) {
    Image *im = c->image;
    address(c, 0);
    to_v(c);
    write_slot(c, -8);
    for (size_t j = 0; j < im->relocs.len; j++) {
        for (size_t z = 0; z < 2; z++) {
            address(c, im->fixups + 16 * j + 8 * z);
            memaddr(c);
            access_mem(c, 8, false);
            write_slot(c, -16);
            two(c, -8, -16, 8, false, false);
            arithmetic_op(c, "add");
            write_slot(c, z ? -32 : -24);
        }
        transfer(c, -32);
        read_slot(c, -24);
        from_v(c);
        memaddr(c);
        access_mem(c, 8, true);
    }
}
void exit_value(Code *c) {
    if (c->m->windows) {
        write_slot(c, -8);
        address(c, c->image->exit->rva);
        memaddr(c);
        access_mem(c, 8, false);
        from_v(c);
        stage(c);
        read_slot(c, -8);
        x(c, X64_MOV_RCX_RAX);
        invoke(c);
    } else {
        x(c, X64_MOV_RDI_RAX);
        do_sys(c, "exit_group");
    }
    trap(c);
}
void startup(Code *c) {
    Image *im = c->image;
    if (im->win && im->leaf) {
        address(c, im->main->rva);
        jump_ptr(c);
        return;
    }
    if (!im->win && !im->shared) {
        x(c, X64_PUSH_RBP);
    }
    prolog(c);
    if (!im->win && im->biased) {
        relocate(c);
    }
    if (im->shared) {
        epilog(c);
        return;
    }
    Name *entry = im->crt ? im->crt : im->main;
    address(c, entry->rva);
    stage(c);
    if (im->win) {
        k(c, 0);
        x(c, X64_MOV_RCX_RAX);
        x(c, X64_MOV_RDX_RAX);
        arm(c, A64_MOV_X1_X0);
    } else if (im->crt) {
        frame(c, 16);
        to_v(c);
        x(c, X64_MOV_RDI_RAX);
    } else {
        frame(c, 24);
        to_v(c);
        x(c, X64_MOV_RSI_RAX);
        arm(c, A64_MOV_X1_X0);
        read_slot(c, 16);
        x(c, X64_MOV_RDI_RAX);
        x(c, X64_XOR_EAX_EAX);
    }
    invoke(c);
    exit_value(c);
}
