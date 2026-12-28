/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/abi.h"
#include "encoding.h"
void lane(Arg *a, Bank bank, size_t id, size_t off, size_t n) {
    a->lane[a->count++] = (Piece){bank, id, off, n, 0};
}
void stack_arg(Cursor *s, Arg *a) {
    size_t align = a->indirect ? 8 : a->type->align, n = a->indirect ? 8 : a->type->size;
    s->stack = align_size(s->c, s->stack, align > 8 ? align : 8);
    lane(a, STACK, s->stack, 0, n);
    s->stack = add_size(s->c, s->stack, align_size(s->c, n, 8));
}
void classify(Cursor *s, Arg *a, IRType *t, bool result) {
    *a = (Arg){.type = t};
    if (!t) {
        return;
    }
    if (s->arm) {
        aapcs(s, a, result);
    } else if (s->windows) {
        win64(s, a, result);
    } else {
        sysv(s, a, result);
    }
}
unsigned gp_id(Cursor *s, size_t id, bool result) {
    static const unsigned linux_regs[] = {7, 6, 2, 1, 8, 9}, win[] = {1, 2, 8, 9};
    return s->arm ? (unsigned)id : result ? (id ? 2 : 0) : s->windows ? win[id] : linux_regs[id];
}
uint64_t bank_slot(Cursor *s, Bank bank, size_t id) {
    if (bank == STACK) {
        return 16 + id;
    }
    if (bank == VEC) {
        return -UINT64_C(256) + 16 * id;
    }
    return (s->arm || s->windows ? -UINT64_C(320) : -UINT64_C(304)) + 8 * id;
}
static Pair *plan(Module *m, Sig *sig, size_t *depth, size_t *out) {
    Pair *pair = NEW(m->c, Pair);
    for (size_t h = 0; h < 2; h++) {
        Plan *p = pair->sides + h;
        Cursor *s = &p->cur;
        *s = (Cursor){m->c, m->windows, h == 1, sig->variadic, 0, 0, m->windows && !h ? 32 : 0};
        classify(s, &p->result, sig->result, true);
        p->count = sig->params.len;
        p->args = alloc_array(m->c, p->count, sizeof(Arg));
        for (size_t j = 0; j < p->count; j++) {
            Arg *a = p->args + j;
            classify(s, a, sig->params.data[j], false);
            if (depth) {
                for (size_t z = 0; z < a->count; z++) {
                    Piece *q = a->lane + z;
                    if (q->bank != STACK) {
                        *depth = add_size(m->c, *depth, 16);
                        q->cell = 0 - *depth;
                    }
                }
            }
        }
        if (out && s->stack > *out) {
            *out = s->stack;
        }
    }
    return pair;
}
const char *helper_name(Context *c, Function *f, Ins *i) {
    if (i->op == COPY) {
        return "D.memmove";
    }
    if (i->op == FILL) {
        return "D.memset";
    }
    if (i->op == FBIN || i->op == FCMP) {
        return format(c, "D.%s.%s.%s", i->op == FBIN ? "fp" : "cmp", i->sub,
                      regtype(f, i->a)->code);
    }
    if (i->op == CAST && !same(i->sub, "bits") &&
        (isfp(regtype(f, i->a)) || isfp(regtype(f, i->d)))) {
        return format(c, "D.fp.%s.%s.%s", i->sub, regtype(f, i->a)->code, regtype(f, i->d)->code);
    }
    return NULL;
}
static Ins *expand_call(Module *m, Function *f, Ins *i) {
    const char *key = helper_name(m->c, f, i);
    if (!key) {
        return i;
    }
    Name *n = get(&m->table, key);
    if (!n || !n->fn) {
        fail(m->c, NULL, "missing helper %s", key);
    }
    Ins *r = NEW(m->c, Ins);
    r->op = CALL;
    r->name = n;
    r->sig = n->sig;
    r->d = i->d;
    if (i->op == COPY || i->op == FILL) {
        r->d = NONE;
        push(m->c, &r->args, index_new(m->c, i->d));
    }
    push(m->c, &r->args, index_new(m->c, i->a));
    if (i->op != CAST) {
        push(m->c, &r->args, index_new(m->c, i->b));
    }
    return r;
}
void plan_function(Module *m, Function *f) {
    Context *c = m->c;
    size_t d = add_size(c, 320, mul_size(c, 16, f->regs.len)), out = m->windows ? 32 : 0;
    f->plan = plan(m, f->name->sig, NULL, NULL);
    for (size_t j = 0; j < f->objects.len; j++) {
        Object *o = f->objects.data[j];
        o->depth = d = allocate_object(c, o, d);
    }
    d = align_size(c, d, STACK_ALIGNMENT);
    for (size_t j = 0; j < f->blocks.len; j++) {
        Block *b = f->blocks.data[j];
        for (size_t z = 0; z < b->ins.len; z++) {
            Ins *i = b->ins.data[z], *r = expand_call(m, f, i);
            if (r->op == CALL || r->op == ICALL) {
                Pair *p = plan(m, r->sig, &d, &out);
                p->call = r;
                i->plan = p;
            }
        }
    }
    f->depth = align_size(c, add_size(c, d, out), STACK_ALIGNMENT);
}
void cell_addr(Code *c, uint64_t d, bool indirect, size_t offset) {
    if (!indirect) {
        frame(c, d + offset);
        return;
    }
    read_slot(c, d);
    from_v(c);
    if (offset) {
        kx(c, offset);
        x(c, X64_ADD_R11_RAX);
        ka(c, 15, offset);
        arm(c, A64_ADD_X17_X17_X15);
    }
}
void copy_cells(Code *c, uint64_t dst, bool di, size_t doff, uint64_t src, bool si, size_t soff,
                size_t n) {
    for (size_t j = 0; j < n;) {
        size_t w = n - j >= 8 ? 8 : n - j >= 4 ? 4 : n - j >= 2 ? 2 : 1;
        while (((di ? 0 : dst) + doff + j) % w || ((si ? 0 : src) + soff + j) % w) {
            w /= 2;
        }
        cell_addr(c, src, si, soff + j);
        memaddr(c);
        access_mem(c, w, false);
        keep(c);
        cell_addr(c, dst, di, doff + j);
        memaddr(c);
        access_mem(c, w, true);
        j += w;
    }
}
static void native(Code *c, Cursor *s, Bank bank, unsigned id, uint64_t cell, bool store) {
    if (s->arm) {
        ka(c, 15, cell);
        arm(c, A64_ADD_X17_X29_X15);
        uint32_t base = bank == VEC ? A64_STR_Q0_AT_X17 : A64_STR_X0_AT_X17;
        arm(c, base | (store ? 0 : A64_LOAD_BIT) | id);
    } else {
        kx(c, cell);
        x(c, X64_ADD_RAX_RBP);
        uint32_t base = bank == VEC ? (store ? X64_STORE_XMM_AT_RAX : X64_LOAD_XMM_AT_RAX)
                                    : (store ? X64_STORE_GP_AT_RAX : X64_LOAD_RAX_AT_RAX);
        x(c, base | (id >= 8 ? X64_REX_R : 0) | ((id & 7) << 3));
    }
}
static void spill(Code *c, Cursor *s) {
    size_t count = s->arm ? 8 : s->windows ? 4 : 6;
    if (s->arm) {
        native(c, s, GP, 8, -128, true);
    }
    for (size_t j = 0; j < count; j++) {
        unsigned id = gp_id(s, j, false);
        native(c, s, GP, !s->arm && id == 1 ? 11 : id, bank_slot(s, GP, j), true);
    }
    for (size_t j = 0; j < (s->windows && !s->arm ? 4 : 8); j++) {
        native(c, s, VEC, (unsigned)j, bank_slot(s, VEC, j), true);
    }
}
void parameters(Code *c) {
    Pair *pair = c->f->plan;
    enum { A64_ARGUMENT_REGISTERS = 8 };
    c->live = (1u << A64_ARGUMENT_REGISTERS) - 1;
    prolog(c);
    c->side = 2;
    spill(c, &pair->sides[1].cur);
    c->live = 0;
    c->side = 1;
    spill(c, &pair->sides[0].cur);
    for (unsigned h = 0; h < 2; h++) {
        Plan *p = pair->sides + h;
        Cursor *s = &p->cur;
        c->side = h + 1;
        if (!h && s->windows && s->variadic) {
            copy_cells(c, 16, false, 0, -320, false, 0, 32);
        }
        for (size_t j = 0; j < p->count; j++) {
            Arg *a = p->args + j;
            Binding *v = c->f->params.data[j];
            Object *o = v->object ? c->f->objects.data[v->id] : NULL;
            bool indirect = o && o->align > STACK_ALIGNMENT;
            uint64_t d = o ? 0 - o->depth : slot(v->id);
            if (indirect) {
                d = (uint64_t)-8;
                local_address(c, o, 0);
                write_slot(c, d);
            }
            if (!isobj(a->type)) {
                k(c, 0);
                write_slot(c, d);
            }
            for (size_t z = 0; z < a->count; z++) {
                Piece q = a->lane[z];
                copy_cells(c, d, indirect, q.off, bank_slot(s, q.bank, q.index), a->indirect, 0,
                           a->indirect ? a->type->size : q.size);
            }
        }
    }
    c->side = 0;
}
static uint64_t result_cell(size_t j) {
    return -UINT64_C(80) + 16 * j;
}
static void result_transfer(Code *c, Plan *p, size_t r, bool returning) {
    Arg *a = &p->result;
    Cursor *s = &p->cur;
    if (!a->type || r == NONE) {
        return;
    }
    bool obj = isobj(a->type);
    if (a->indirect) {
        if (returning) {
            uint64_t hidden = s->arm ? -UINT64_C(128) : bank_slot(s, GP, 0);
            copy_cells(c, hidden, true, 0, slot(r), true, 0, a->type->size);
            if (!s->arm) {
                read_slot(c, hidden);
            }
        }
        return;
    }
    if (!returning) {
        if (!s->arm) {
            x(c, X64_MOV_R11_RAX);
        }
        for (size_t z = 0; z < a->count; z++) {
            Piece q = a->lane[z];
            unsigned id = gp_id(s, q.index, true);
            native(c, s, q.bank,
                   q.bank == VEC        ? (unsigned)q.index
                   : !s->arm && id == 0 ? 11
                                        : id,
                   result_cell(z), true);
        }
        if (!obj) {
            k(c, 0);
            write_slot(c, slot(r));
        }
    }
    for (size_t z = 0; z < a->count; z++) {
        Piece q = a->lane[z];
        uint64_t d = result_cell(z);
        if (returning) {
            k(c, 0);
            write_slot(c, d);
            copy_cells(c, d, false, 0, slot(r), obj, q.off, q.size);
        } else {
            copy_cells(c, slot(r), obj, q.off, d, false, 0, q.size);
        }
    }
    if (returning) {
        for (size_t j = 0; j < 2; j++) {
            for (size_t z = 0; z < a->count; z++) {
                Piece q = a->lane[z];
                unsigned id = q.bank == VEC ? (unsigned)q.index : gp_id(s, q.index, true);
                if ((q.bank == GP && !id) == (j == 1)) {
                    native(c, s, q.bank, id, result_cell(z), false);
                }
            }
        }
    }
}
void return_op(Code *c, Ins *i) {
    Pair *pair = c->f->plan;
    for (unsigned h = 0; h < 2; h++) {
        c->side = h + 1;
        result_transfer(c, pair->sides + h, i->a, true);
    }
    c->side = 0;
    epilog(c);
}
static void outgoing(Code *c, Plan *p, Ins *i) {
    for (size_t j = 0; j < p->count; j++) {
        Arg *a = p->args + j;
        for (size_t z = 0; z < a->count; z++) {
            Piece q = a->lane[z];
            uint64_t d = q.bank == STACK ? q.index - c->f->depth : q.cell;
            if (q.size < 8) {
                k(c, 0);
                write_slot(c, d);
            }
            copy_cells(c, d, false, 0, slot(arg(i, j)), isobj(a->type) && !a->indirect, q.off,
                       q.size);
        }
    }
}
static void registers(Code *c, Plan *p, Ins *i) {
    Cursor *s = &p->cur;
    if (p->result.indirect && !s->arm && !s->windows) {
        native(c, s, GP, 7, slot(i->d), false);
    }
    for (size_t pass = 0; pass < 3; pass++) {
        for (size_t j = 0; j < p->count; j++) {
            Arg *a = p->args + j;
            for (size_t z = 0; z < a->count; z++) {
                Piece q = a->lane[z];
                if (q.bank == STACK) {
                    continue;
                }
                unsigned id = q.bank == VEC ? (unsigned)q.index : gp_id(s, q.index, false);
                if (pass == (q.bank == VEC ? 0 : !s->arm && id == 1 ? 2 : 1)) {
                    native(c, s, q.bank, id, q.cell, false);
                    if (s->arm && q.bank == GP) {
                        c->live |= 1u << id;
                    }
                }
            }
        }
    }
    if (p->result.indirect && (s->arm || s->windows)) {
        native(c, s, GP, s->arm ? 8 : gp_id(s, 0, false), slot(i->d), false);
        if (s->arm) {
            c->live |= 1u << 8;
        }
    }
    if (!s->arm && !s->windows && s->variadic) {
        x(c, X64_XOR_EAX_EAX);
        x(c, X64_MOV_AL_IMM8 | (unsigned)s->fp);
    }
}
void call_op(Code *c, Ins *i) {
    Pair *pair = i->plan;
    i = pair->call;
    if (i->op == ICALL) {
        pointer_reg(c, i->a);
    } else {
        address(c, i->name->rva);
        if (i->name->contract && !i->name->special) {
            memaddr(c);
            access_mem(c, 8, false);
            from_v(c);
        }
    }
    stage(c);
    for (unsigned j = 0; j < 2; j++) {
        c->side = j + 1;
        outgoing(c, pair->sides + j, i);
    }
    for (unsigned j = 0; j < 2; j++) {
        c->side = j + 1;
        registers(c, pair->sides + j, i);
    }
    c->side = 0;
    invoke(c);
    for (unsigned j = 2; j; j--) {
        c->side = j;
        result_transfer(c, pair->sides + j - 1, i->d, false);
    }
    c->side = 0;
}
