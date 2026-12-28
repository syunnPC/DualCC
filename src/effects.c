/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/abi.h"
#include "encoding.h"
static void literal(Code *c, uint64_t d, uint64_t value) {
    k(c, value);
    write_slot(c, d);
}
static void binary(Code *c, uint64_t d, const char *op, uint64_t a, uint64_t b) {
    two(c, a, b, 8, false, false);
    if (same(op, "eq") || same(op, "sle")) {
        comparison(c, op);
    } else {
        arithmetic_op(c, op);
    }
    write_slot(c, d);
}
static void immediate(Code *c, uint64_t d, const char *op, uint64_t a, uint64_t value) {
    literal(c, -104, value);
    binary(c, d, op, a, -104);
}
/* The four open flags at bits 14..17 trade places in pairs on Arm. */
void open_flags(Code *c, uint64_t src) {
    const uint64_t direct_largefile = 0xc000, directory_nofollow = 0x30000;
    c->side = 2;
    immediate(c, -8, "and", src, ~(direct_largefile | directory_nofollow));
    immediate(c, -16, "and", src, direct_largefile);
    immediate(c, -16, "shl", -16, 2);
    immediate(c, -24, "and", src, directory_nofollow);
    immediate(c, -24, "lshr", -24, 2);
    binary(c, -8, "or", -8, -16);
    binary(c, -8, "or", -8, -24);
    c->side = 0;
}
static void store_v(Code *c, uint64_t p, size_t off) {
    keep(c);
    cell_addr(c, p, true, off);
    memaddr(c);
    access_mem(c, 8, true);
}
static void save(Code *c, Ins *i) {
    uint64_t p = slot(i->a);
    address(c, i->resume);
    to_v(c);
    store_v(c, p, 0);
    x(c, X64_MOV_RAX_RSP);
    arm(c, A64_MOV_X0_SP);
    store_v(c, p, 8);
    x(c, X64_MOV_RAX_RBP);
    arm(c, A64_MOV_X0_X29);
    store_v(c, p, 16);
    k(c, 0);
    write_reg(c, i->d);
    jump_to(c, label_pc(c, i->b));
    if (c->output && c->pc != i->resume) {
        fail(c->c, NULL, "invalid continuation");
    }
    i->resume = c->pc;
}
static void restore(Code *c, Ins *i) {
    for (size_t j = 0; j < 3; j++) {
        copy_cells(c, 0 - UINT64_C(8) * (j + 1), false, 0, slot(i->a), true, j * 8, 8);
    }
    immediate(c, -32, "eq", slot(i->b), 0);
    binary(c, -32, "or", slot(i->b), -32);
    copy_cells(c, -24, true, (size_t)-40, -32, false, 0, 8);
    copy_cells(c, -24, true, (size_t)-48, -8, false, 0, 8);
    transfer(c, -16);
    frame(c, -24);
    x(c, X64_LOAD_RBP_AT_R11);
    arm(c, A64_LDR_X29_AT_X17);
    x(c, X64_MOV_RSP_RDX);
    arm(c, A64_MOV_SP_X2);
    transfer(c, -40);
    frame(c, -48);
    x(c, X64_LOAD_R11_AT_R11);
    arm(c, A64_LDR_X17_AT_X17);
    back(c);
    jump_ptr(c);
}
static void env(Code *c, Ins *i) {
    bool write = i->sub[0] == 'w', flags = strstr(i->sub, "Flags") != NULL;
    static const unsigned map[2][2][5] = {{{13, 14}, {0, 2, 3, 4, 5}}, {{23, 22}, {0, 1, 2, 3, 4}}};
    for (unsigned h = 0; h < 2; h++) {
        c->side = h + 1;
        if (h) {
            arm(c, flags ? A64_MRS_FPSR : A64_MRS_FPCR);
        } else {
            frame(c, -64);
            memaddr(c);
            x(c, X64_STMXCSR_AT_RAX);
            access_mem(c, 4, false);
        }
        write_slot(c, -8);
        uint64_t mask = 0;
        const unsigned *bits = map[h][flags];
        for (unsigned j = 0; j < (flags ? 5u : 2u); j++) {
            mask |= UINT64_C(1) << bits[j];
        }
        if (write) {
            immediate(c, -16, "and", -8, ~mask);
        } else {
            literal(c, -16, 0);
        }
        for (unsigned j = 0; j < (flags ? 5u : 2u); j++) {
            unsigned z = write && h && !flags ? 1 - j : j;
            immediate(c, -24, "lshr", write ? slot(i->a) : (uint64_t)-8, write ? z : bits[z]);
            immediate(c, -24, "and", -24, 1);
            immediate(c, -24, "shl", -24, write ? bits[z] : z);
            binary(c, -16, "or", -16, -24);
        }
        read_slot(c, -16);
        if (write) {
            if (h) {
                arm(c, flags ? A64_MSR_FPSR : A64_MSR_FPCR);
            } else {
                write_slot(c, -64);
                frame(c, -64);
                memaddr(c);
                x(c, X64_LDMXCSR_AT_RAX);
            }
            k(c, 0);
        }
        write_reg(c, i->d);
    }
    c->side = 0;
}
void effect(Code *c, Ins *i) {
    if (i->op == SAVE) {
        save(c, i);
    } else if (i->op == RESTORE) {
        restore(c, i);
    } else {
        env(c, i);
    }
}
static void cursor_start(Code *c, Ins *i, Cursor *s) {
    uint64_t p = slot(i->a);
    size_t gp = s->arm ? 8 : s->windows ? 4 : 6;
    size_t stack = s->windows && !s->arm && s->gp < 4 ? 8 * s->gp : s->stack;
    frame(c, 16 + stack);
    to_v(c);
    store_v(c, p, 0);
    frame(c, -256);
    to_v(c);
    store_v(c, p, 8);
    frame(c, -128);
    to_v(c);
    store_v(c, p, 16);
    k(c, (uint32_t)(8 * (s->gp - gp)) | ((uint64_t)(uint32_t)(16 * (s->fp - 8)) << 32));
    store_v(c, p, 24);
}
static void select_address(Code *c) {
    binary(c, -72, "and", -72, -48);
    immediate(c, -80, "xor", -48, UINT64_MAX);
    binary(c, -80, "and", -80, -64);
    binary(c, -72, "or", -72, -80);
}
static void cursor_arg(Code *c, Ins *i, Cursor *s) {
    uint64_t p = slot(i->a);
    IRType *t = i->type;
    Cursor init = {s->c, s->windows, s->arm, true, 0, 0, 0};
    Arg a;
    classify(&init, &a, t, false);
    bool home = s->windows && !s->arm, stack = home || a.lane[0].bank == STACK;
    size_t n = a.indirect ? 8 : t->size;
    size_t align = !a.indirect && t->align > 8 && !home ? 16 : 8;
    for (size_t j = 0; j < 5; j++) {
        uint64_t d = 0 - UINT64_C(8) * (j + 1);
        copy_cells(c, d, false, 0, p, true, j == 4 ? 28 : j * 8, j < 3 ? 8 : 4);
        if (j >= 3) {
            read_slot(c, d);
            norm(c, 4, true);
            write_slot(c, d);
        }
    }
    immediate(c, -56, "add", -8, align - 1);
    immediate(c, -56, "and", -56, 0 - align);
    size_t delta[2] = {init.gp * 8, init.fp * 16};
    if (align == 16 && delta[0]) {
        immediate(c, -32, "add", -32, 15);
        immediate(c, -32, "and", -32, (uint64_t)-16);
    }
    literal(c, -48, stack ? 0 : 1);
    for (size_t j = 0; j < 2; j++) {
        if (!delta[j]) {
            continue;
        }
        immediate(c, -88, "sle", j ? (uint64_t)-40 : (uint64_t)-32, 0 - delta[j]);
        binary(c, -48, "and", -48, -88);
    }
    read_slot(c, -48);
    arithmetic_op(c, "neg");
    write_slot(c, -48);
    bool split = s->windows && s->arm && a.count == 2;
    if (split) {
        immediate(c, -48, "sle", -32, (uint64_t)-8);
        read_slot(c, -48);
        arithmetic_op(c, "neg");
        write_slot(c, -48);
    }
    if (!isobj(t)) {
        literal(c, slot(i->d), 0);
    }
    for (size_t j = 0; j < (stack ? 1 : a.count); j++) {
        Piece q = a.lane[j];
        size_t off = stack ? 0 : q.off;
        if (split && j) {
            immediate(c, -48, "sle", -32, (uint64_t)-16);
            read_slot(c, -48);
            arithmetic_op(c, "neg");
            write_slot(c, -48);
        }
        immediate(c, -64, "add", -56, split ? 0 : off);
        if (!stack) {
            bool fp = q.bank == VEC;
            binary(c, -72, "add", fp ? (uint64_t)-24 : (uint64_t)-16,
                   fp ? (uint64_t)-40 : (uint64_t)-32);
            immediate(c, -72, "add", -72, q.index * (fp ? 16 : 8));
            select_address(c);
        } else {
            read_slot(c, -64);
            write_slot(c, -72);
        }
        if (a.indirect) {
            copy_cells(c, -72, false, 0, -72, true, 0, 8);
        }
        copy_cells(c, slot(i->d), isobj(t), off, -72, true, 0,
                   stack || a.indirect ? t->size : q.size);
        if (split) {
            immediate(c, -80, "xor", -48, UINT64_MAX);
            immediate(c, -80, "and", -80, 8);
            binary(c, -56, "add", -56, -80);
        }
    }
    if (!split) {
        immediate(c, -64, "add", -56, align_size(c->c, n, 8));
        read_slot(c, -8);
        write_slot(c, -72);
        select_address(c);
    } else {
        read_slot(c, -56);
        write_slot(c, -72);
    }
    copy_cells(c, p, true, 0, -72, false, 0, 8);
    for (size_t j = 0; j < 2; j++) {
        if (!delta[j] || home) {
            continue;
        }
        uint64_t d = j ? (uint64_t)-40 : (uint64_t)-32;
        immediate(c, -72, "add", d, delta[j]);
        if (s->arm) {
            literal(c, -64, 0);
        } else {
            read_slot(c, d);
            write_slot(c, -64);
        }
        select_address(c);
        copy_cells(c, p, true, 24 + 4 * j, -72, false, 0, 4);
    }
}
void variadic(Code *c, Ins *i) {
    if (i->op == VAEND) {
        return;
    }
    if (i->op == VACOPY) {
        copy_cells(c, slot(i->a), true, 0, slot(i->b), true, 0, 32);
        return;
    }
    Pair *pair = c->f->plan;
    for (unsigned j = 0; j < 2; j++) {
        c->side = j + 1;
        Cursor *s = &pair->sides[j].cur;
        if (i->op == VASTART) {
            cursor_start(c, i, s);
        } else {
            cursor_arg(c, i, s);
        }
    }
    c->side = 0;
}
