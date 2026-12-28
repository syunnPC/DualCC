/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/ir.h"
typedef struct {
    Vec edges;
    unsigned char *in, *gen, *need;
    bool seen;
} Flow;
typedef struct {
    Module *m;
    Function *f;
    Flow *block;
} Check;
static void require(Context *c, bool ok) {
    if (!ok) {
        fail(c, NULL, "invalid DCC1 object or type");
    }
}
static bool aligned(size_t n) {
    return n && n <= ELF_SEGMENT_ALIGNMENT && !(n & (n - 1));
}
static IRType *reg(Check *v, size_t id, bool use) {
    if (id >= v->f->regs.len) {
        fail(v->m->c, NULL, "invalid register in %s", v->f->name->text);
    }
    unsigned char mask = (unsigned char)(1u << (id % 8));
    if (use && !(v->block->gen[id / 8] & mask)) {
        v->block->need[id / 8] |= mask;
    }
    return regtype(v->f, id);
}
static void define(Check *v, size_t id, IRType *t) {
    if (isobj(t)) {
        require(v->m->c, reg(v, id, true) == ptr);
        return;
    }
    require(v->m->c, t && reg(v, id, false) == t);
    v->block->gen[id / 8] |= (unsigned char)(1u << (id % 8));
}
static void edge(Check *v, size_t l) {
    require(v->m->c, l < v->f->blocks.len);
    push(v->m->c, &v->block->edges, index_new(v->m->c, l));
}
static bool integer_type(IRType *t) {
    return t == i8 || t == i16 || t == i32 || t == i64;
}
static bool oneof(const char *s, const char *list) {
    if (!s || !*s || strchr(s, ' ')) {
        return false;
    }
    size_t n = strlen(s);
    while (*list) {
        if (!strncmp(list, s, n) && (!list[n] || list[n] == ' ')) {
            return true;
        }
        while (*list && *list != ' ') {
            list++;
        }
        if (*list) {
            list++;
        }
    }
    return false;
}
static bool conversion(IRType *a, IRType *d, const char *s) {
    if (same(s, "bits")) {
        return a->size == d->size;
    }
    if (same(s, "ptrtoint")) {
        return a == ptr && integer_type(d);
    }
    if (same(s, "inttoptr")) {
        return d == ptr && integer_type(a);
    }
    if (same(s, "fwidth")) {
        return isfp(a) && isfp(d) && a != d;
    }
    if (oneof(s, "sitof uitof")) {
        return (a == i32 || a == i64) && isfp(d);
    }
    if (oneof(s, "ftosi ftoui")) {
        return (d == i32 || d == i64) && isfp(a);
    }
    return integer_type(a) && integer_type(d) &&
           (same(s, "trunc") ? a->size > d->size : oneof(s, "sext zext") && a->size < d->size);
}
static void reference(Context *c, Name *n, uint64_t off) {
    require(c, n && (n->fn || n->global || n->contract || n->special) && (n->data || !off));
    n->used = true;
}
static void instruction(Check *v, Ins *i) {
    Context *c = v->m->c;
    const char *s = i->sub;
    size_t a = i->a, b = i->b, d = i->d;
    IRType *x, *y, *t;
    switch (i->op) {
        case CONST:
            t = reg(v, d, false);
            require(c, (t != ptr || !i->value) && (t->size == 8 || !(i->value >> (8 * t->size))));
            break;
        case MOV:
            t = reg(v, a, true);
            break;
        case LOCAL:
            require(c,
                    a < v->f->objects.len && i->value <= ((Object *)v->f->objects.data[a])->size);
            t = ptr;
            break;
        case SYMBOL:
            reference(c, i->name, i->value);
            t = ptr;
            break;
        case CAST:
            t = reg(v, d, false);
            require(c, conversion(reg(v, a, true), t, s));
            break;
        case UN:
            t = reg(v, a, true);
            require(c, isfp(t) ? same(s, "fneg") : integer_type(t) && oneof(s, "neg not"));
            break;
        case BIN:
        case ICMP:
        case FBIN:
        case FCMP:
            x = reg(v, a, true);
            y = reg(v, b, true);
            if (i->op == BIN) {
                require(c,
                        integer_type(x) && integer_type(y) &&
                            (oneof(s, "shl lshr ashr") ||
                             (x == y && oneof(s, "add sub mul udiv sdiv urem srem and or xor"))));
                t = x;
            } else if (i->op == ICMP) {
                require(c, x == y && !isfp(x) &&
                               oneof(s, "eq ne slt sle sgt sge ult ule ugt uge") &&
                               (x != ptr || s[0] != 's'));
                t = i32;
            } else {
                require(c, isfp(x) && x == y &&
                               oneof(s, i->op == FBIN ? "add sub mul div"
                                                      : "eq ne lt le gt ge unordered"));
                t = i->op == FBIN ? x : i32;
            }
            break;
        case OFFSET:
            require(c, reg(v, a, true) == ptr && reg(v, b, true) == i64);
            t = ptr;
            break;
        case LOAD:
            require(c, reg(v, a, true) == ptr && aligned(b) && i->value <= 1);
            t = reg(v, d, false);
            break;
        case STORE:
            require(c, reg(v, a, true) == ptr && aligned(i->value >> 1));
            reg(v, b, true);
            return;
        case COPY:
        case FILL:
            require(c, reg(v, d, true) == ptr && reg(v, a, true) == (i->op == COPY ? ptr : i8) &&
                           reg(v, b, true) == i64);
            return;
        case CALL:
        case ICALL:
            if (i->op == CALL) {
                reference(c, i->name, 0);
                require(c, !i->name->data && sig_matches(i->name->sig, i->sig));
            } else {
                require(c, reg(v, a, true) == ptr);
            }
            require(c, i->args.len == i->sig->params.len);
            for (size_t j = 0; j < i->args.len; j++) {
                IRType *p = i->sig->params.data[j];
                require(c, reg(v, arg(i, j), true) == (isobj(p) ? ptr : p));
            }
            t = i->sig->result;
            if (d == NONE) {
                require(c, !isobj(t));
                return;
            }
            break;
        case SYS:
            require(c, !v->m->windows && i->value < syscall_count &&
                           (i->args.len == syscalls[i->value].count || i->args.len == 6));
            for (size_t j = 0; j < i->args.len; j++) {
                require(c, reg(v, arg(i, j), true) == i64);
            }
            t = i64;
            break;
        case VASTART:
        case VAEND:
        case VACOPY:
            require(c, reg(v, a, true) == ptr && (i->op != VACOPY || reg(v, b, true) == ptr) &&
                           (i->op != VASTART || v->f->name->sig->variadic));
            return;
        case VAARG:
            t = i->type;
            require(c, reg(v, a, true) == ptr && t && t != i8 && t != i16 && t != f32);
            break;
        case ENV:
            require(c, reg(v, a, true) == i32 &&
                           oneof(s, "readControl readFlags writeControl writeFlags"));
            t = i32;
            break;
        case SAVE:
            require(c, reg(v, a, true) == ptr);
            edge(v, b);
            t = i32;
            break;
        case RESTORE:
            require(c, reg(v, a, true) == ptr && reg(v, b, true) == i32);
            return;
        case GOTO:
            edge(v, a);
            return;
        case IF:
            require(c, !isfp(reg(v, a, true)));
            edge(v, b);
            edge(v, d);
            return;
        case SWITCH:
            require(c, integer_type(reg(v, a, true)));
            edge(v, b);
            for (size_t j = 0; j < i->args.len; j++) {
                Edge *e = i->args.data[j];
                edge(v, e->label);
                for (size_t k = 0; k < j; k++) {
                    require(c, e->value != ((Edge *)i->args.data[k])->value);
                }
            }
            return;
        case IJUMP:
            require(c, reg(v, a, true) == ptr && i->args.len);
            for (size_t j = 0; j < i->args.len; j++) {
                edge(v, arg(i, j));
                for (size_t k = 0; k < j; k++) {
                    require(c, arg(i, j) != arg(i, k));
                }
            }
            return;
        case RET:
            t = v->f->name->sig->result;
            require(c, t ? reg(v, a, true) == (isobj(t) ? ptr : t) : a == NONE);
            return;
        case HALT:
            require(c, reg(v, a, true) == i32);
            return;
        case UNREACHABLE:
            return;
        default:
            fail(c, NULL, "unknown opcode");
    }
    define(v, d, t);
}
/* A constant function-relative address can be checked against its admissible
   labels once exact block offsets are known. Reject unknown pointer origins. */
static void jump_origin(Context *c, Function *f, Block *b, Ins *jump) {
    require(c, b->ins.len >= 4);
    size_t j = b->ins.len - 4;
    Ins *base = b->ins.data[j], *delta = b->ins.data[j + 1], *add = b->ins.data[j + 2];
    require(c, base->op == SYMBOL && base->name == f->name && !base->value && delta->op == CONST &&
                   add->op == OFFSET && add->a == base->d && add->b == delta->d &&
                   jump->a == add->d);
    jump->value = delta->value;
}
static void function(Module *m, Function *f) {
    Context *c = m->c;
    Sig *s = f->name->sig;
    require(c, f->blocks.len && s->fixed == f->params.len && s->params.len == s->fixed);
    size_t n = f->regs.len / 8 + 1;
    Flow *flow = alloc_array(c, f->blocks.len, sizeof(Flow));
    for (size_t j = 0; j < f->objects.len; j++) {
        Object *o = f->objects.data[j];
        require(c, o->size && aligned(o->align));
    }
    for (size_t j = 0; j < f->blocks.len; j++) {
        Block *b = f->blocks.data[j];
        require(c, b->ins.len && b->id == j);
        Flow *p = flow + j;
        p->in = alloc_array(c, n, 1);
        p->need = alloc_array(c, n, 1);
        p->gen = alloc_array(c, n, 1);
        Check v = {m, f, p};
        for (size_t k = 0; k < b->ins.len; k++) {
            Ins *i = b->ins.data[k];
            require(c, (i->op >= SAVE) == (k + 1 == b->ins.len));
            instruction(&v, i);
            if (i->op == IJUMP) {
                jump_origin(c, f, b, i);
            }
        }
    }
    flow->seen = true;
    for (size_t j = 0; j < s->fixed; j++) {
        Binding *v = f->params.data[j];
        IRType *t = s->params.data[j];
        require(c, v->object == isobj(t));
        for (size_t z = 0; z < j; z++) {
            Binding *old = f->params.data[z];
            require(c, old->object != v->object || old->id != v->id);
        }
        if (v->object) {
            require(c, v->id < f->objects.len);
            Object *o = f->objects.data[v->id];
            require(c, o->size == t->size && o->align >= t->align);
        } else {
            require(c, v->id < f->regs.len && regtype(f, v->id) == t);
            flow->in[v->id / 8] |= (unsigned char)(1u << (v->id % 8));
        }
    }
    bool changed;
    do {
        changed = false;
        for (size_t j = 0; j < f->blocks.len; j++) {
            Flow *p = flow + j;
            if (!p->seen) {
                continue;
            }
            for (size_t z = 0; z < p->edges.len; z++) {
                Flow *q = flow + *(size_t *)p->edges.data[z];
                for (size_t k = 0; k < n; k++) {
                    unsigned char out = p->in[k] | p->gen[k];
                    if (q->seen) {
                        out &= q->in[k];
                    }
                    changed |= out != q->in[k];
                    q->in[k] = out;
                }
                changed |= !q->seen;
                q->seen = true;
            }
        }
    } while (changed);
    for (size_t j = 0; j < f->blocks.len; j++) {
        Flow *p = flow + j;
        for (size_t k = 0; k < n; k++) {
            if (p->seen && (p->need[k] & ~p->in[k])) {
                fail(c, NULL, "undefined register in %s block %zu", f->name->text, j);
            }
        }
    }
}
void ir_check(Module *m) {
    Context *c = m->c;
    for (size_t j = 0; j < m->layouts.len; j++) {
        IRType *t = m->layouts.data[j];
        require(c, t->size && aligned(t->align) && !(t->size % t->align));
        size_t last_end = 0, unit = 0, bit_end = 0;
        for (size_t k = 0; k < t->fields.len; k++) {
            Field *v = t->fields.data[k];
            if (same(t->code, "struct")) {
                if (v->offset < last_end) {
                    require(c, v->width && bit_end && v->offset == unit && v->bit >= bit_end);
                }
                unit = v->offset;
                bit_end = v->bit + v->width;
                last_end = add_size(c, v->offset, v->type->size);
            }
            require(c, v->offset <= t->size && v->type->size <= t->size - v->offset &&
                           (!same(t->code, "union") || !v->offset) &&
                           (!v->width ? !v->bit
                                      : integer_type(v->type) && v->width <= 64 &&
                                            v->bit <= v->type->size * 8 &&
                                            v->width <= v->type->size * 8 - v->bit));
        }
    }
    for (size_t j = 0; j < m->sigs.len; j++) {
        Sig *s = m->sigs.data[j];
        require(c, s->fixed <= s->params.len && (s->variadic || s->fixed == s->params.len));
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        Global *g = n->global;
        require(c, !n->tentative || (g && same(g->section, "bss")));
        if (n->contract && same(m->kind, "auto")) {
            require(c, same(n->contract->text, n->data ? "C.data" : "C.function"));
        }
        if (g) {
            if (m->windows && g->align > PE_SECTION_ALIGNMENT) {
                fail(c, NULL, "PE global %s exceeds section alignment of %d", n->text,
                     PE_SECTION_ALIGNMENT);
            }
            require(c, g->size && aligned(g->align) && oneof(g->section, "r rw bss") &&
                           g->init.len == (same(g->section, "bss") ? 0 : g->size));
            require(c, !g->fixes.len || same(g->section, "rw"));
            for (size_t z = 0; z < g->fixes.len; z++) {
                Fix *v = g->fixes.data[z];
                reference(c, v->name, v->addend);
                require(c, g->align >= 8 && v->offset % 8 == 0 && v->offset <= g->init.len &&
                               g->init.len - v->offset >= 8);
                for (size_t k = 0; k < z; k++) {
                    require(c, ((Fix *)g->fixes.data[k])->offset != v->offset);
                }
            }
        }
        if (n->fn) {
            function(m, n->fn);
        }
    }
    if (m->entry) {
        require(c, m->entry->fn || m->entry->special || m->entry->contract);
    }
}
