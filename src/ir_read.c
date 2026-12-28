/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/ir.h"
extern const char *const forms[];
typedef struct {
    Context *c;
    Module *m;
    const char *p, *end;
    size_t lines;
} Reader;
static _Noreturn void bad(Reader *r) {
    fail(r->c, NULL, "invalid DCC1 record %zu", r->lines + 1);
}
static bool match(Reader *r, const char *s) {
    size_t n = strlen(s);
    if (n > (size_t)(r->end - r->p) || memcmp(r->p, s, n)) {
        return false;
    }
    r->p += n;
    return true;
}
static void need(Reader *r, const char *s) {
    if (!match(r, s)) {
        bad(r);
    }
}
static void end(Reader *r) {
    need(r, "]\n");
    r->lines++;
}
static bool item(Reader *r, size_t j) {
    if (match(r, "]")) {
        return false;
    }
    if (j) {
        need(r, ",");
    }
    return true;
}
static size_t id(Reader *r) {
    size_t n = 0;
    const char *p = r->p;
    while (r->p < r->end && *r->p >= '0' && *r->p <= '9') {
        n = add_size(r->c, mul_size(r->c, n, 10), (size_t)(*r->p++ - '0'));
    }
    if (p == r->p || n == NONE) {
        bad(r);
    }
    return n;
}
static size_t next(Reader *r) {
    need(r, ",");
    return id(r);
}
static void dense(Reader *r, size_t n) {
    if (id(r) != n) {
        bad(r);
    }
}
static void *lookup_id(Reader *r, Vec *v, size_t j) {
    if (j >= v->len) {
        bad(r);
    }
    return v->data[j];
}
static Name *name(Reader *r) {
    return lookup_id(r, &r->m->names, id(r));
}
static Sig *sig(Reader *r) {
    return lookup_id(r, &r->m->sigs, id(r));
}
static bool boolean(Reader *r) {
    if (match(r, "true")) {
        return true;
    }
    need(r, "false");
    return false;
}
static const char *str(Reader *r) {
    need(r, "\"");
    const char *start = r->p;
    while (r->p < r->end && *r->p != '"') {
        if (*r->p < '!' || *r->p > '~' || *r->p == '\\') {
            bad(r);
        }
        r->p++;
    }
    size_t n = (size_t)(r->p - start);
    need(r, "\"");
    return slice(r->c, start, n);
}
static unsigned digit(Reader *r) {
    if (r->p == r->end) {
        bad(r);
    }
    int v = digit_value(*r->p++);
    if (v < 0 || v > 15) {
        bad(r);
    }
    return (unsigned)v;
}
static Bytes bytes(Reader *r) {
    Bytes b = {0};
    need(r, "\"");
    while (!match(r, "\"")) {
        unsigned v = digit(r);
        v = v * 16 + digit(r);
        put_le(r->c, &b, v, 1);
    }
    return b;
}
static uint64_t bits(Reader *r, size_t w) {
    need(r, "\"");
    uint64_t v = 0;
    for (size_t j = 0; j < 2 * w; j++) {
        v = (v << 4) | digit(r);
    }
    need(r, "\"");
    return v;
}
static IRType *type(Reader *r) {
    if (match(r, "[\"obj\",")) {
        IRType *t = lookup_id(r, &r->m->layouts, id(r));
        need(r, "]");
        return t;
    }
    IRType *t = ir_scalar(str(r));
    if (!t) {
        bad(r);
    }
    return t;
}
static void types(Reader *r, Vec *v) {
    need(r, "[");
    while (item(r, v->len)) {
        push(r->c, v, type(r));
    }
}
static Ins *instruction(Reader *r, Function *f) {
    Ins *i = NEW(r->c, Ins);
    i->a = i->b = i->d = NONE;
    need(r, ",");
    const char *s = str(r);
    while (i->op < OP_COUNT && !same(s, opcode[i->op])) {
        i->op++;
    }
    if (i->op == OP_COUNT) {
        bad(r);
    }
    for (const char *p = forms[i->op]; *p; p++) {
        need(r, ",");
        switch (*p) {
            case 's':
                i->sub = str(r);
                break;
            case 'd':
            case 'D':
                i->d = *p == 'D' && match(r, "null") ? NONE : id(r);
                break;
            case 'a':
            case 'A':
                i->a = *p == 'A' && match(r, "null") ? NONE : id(r);
                break;
            case 'b':
                i->b = id(r);
                break;
            case 'g':
                i->sig = sig(r);
                break;
            case 'n':
                i->name = name(r);
                break;
            case 'k':
                i->value = bits(r, 8);
                break;
            case 'v': {
                IRType *t = lookup_id(r, &f->regs, i->d);
                i->value = bits(r, t->size);
                break;
            }
            case 'w':
                i->value = mul_size(r->c, id(r), 2);
                break;
            case 't':
                i->value |= boolean(r);
                break;
            case 'u':
                i->type = type(r);
                break;
            case 'y': {
                i->value = syscall_index(str(r));
                if (i->value == syscall_count) {
                    bad(r);
                }
                break;
            }
            case 'r':
            case 'e':
                need(r, "[");
                while (item(r, i->args.len)) {
                    if (*p == 'r') {
                        push(r->c, &i->args, index_new(r->c, id(r)));
                    } else {
                        need(r, "[");
                        IRType *t = lookup_id(r, &f->regs, i->a);
                        Edge *e = NEW(r->c, Edge);
                        e->value = bits(r, t->size);
                        e->label = next(r);
                        need(r, "]");
                        push(r->c, &i->args, e);
                    }
                }
                break;
        }
    }
    end(r);
    return i;
}
static Name *definition(Reader *r) {
    Name *n = name(r);
    if (n->global || n->fn || n->contract) {
        bad(r);
    }
    need(r, ",");
    return n;
}
static void function(Reader *r) {
    Name *n = definition(r);
    n->sig = sig(r);
    Function *f = n->fn = NEW(r->c, Function);
    f->name = n;
    need(r, ",");
    types(r, &f->regs);
    for (size_t j = 0; j < f->regs.len; j++) {
        if (isobj(regtype(f, j))) {
            bad(r);
        }
    }
    need(r, ",[");
    while (item(r, f->objects.len)) {
        Object *o = NEW(r->c, Object);
        need(r, "[");
        o->size = id(r);
        o->align = next(r);
        need(r, "]");
        push(r->c, &f->objects, o);
    }
    need(r, ",[");
    while (item(r, f->params.len)) {
        Binding *b = NEW(r->c, Binding);
        need(r, "[");
        b->object = match(r, "\"obj\"");
        if (!b->object) {
            need(r, "\"reg\"");
        }
        b->id = next(r);
        need(r, "]");
        push(r->c, &f->params, b);
    }
    end(r);
    while (match(r, "[\"block\",")) {
        Block *b = NEW(r->c, Block);
        b->id = f->blocks.len;
        dense(r, b->id);
        end(r);
        push(r->c, &f->blocks, b);
        while (match(r, "[\"i\",")) {
            dense(r, b->ins.len);
            push(r->c, &b->ins, instruction(r, f));
        }
    }
    need(r, "[\"endfn\"");
    end(r);
}
Module *ir_read(Context *c, Bytes buf, const char *os) {
    Module *m = new_module(c, os);
    if (!buf.len) {
        fail(c, NULL, "empty object");
    }
    Reader reader = {c, m, (char *)buf.data, (char *)buf.data + buf.len, 0}, *r = &reader;
    need(r, "[\"dcc-ir\",1,");
    if (!same(str(r), os)) {
        fail(c, NULL, "object target mismatch");
    }
    need(r, ",");
    m->kind = str(r);
    if (!same(m->kind, "auto") && !same(m->kind, "exe") && !same(m->kind, "shared")) {
        bad(r);
    }
    need(r, ",\"lp64\",");
    size_t entry = match(r, "null") ? NONE : id(r);
    end(r);
    while (match(r, "[\"name\",")) {
        dense(r, m->names.len);
        need(r, ",");
        Bytes b = bytes(r);
        if (!b.len || memchr(b.data, 0, b.len)) {
            bad(r);
        }
        const char *key = finish(c, &b);
        if (get(&m->table, key)) {
            bad(r);
        }
        ir_name(m, key);
        end(r);
    }
    if (entry != NONE) {
        m->entry = lookup_id(r, &m->names, entry);
    }
    while (match(r, "[\"layout\",")) {
        IRType *t = NEW(c, IRType);
        t->id = m->layouts.len;
        dense(r, t->id);
        need(r, ",");
        t->code = str(r);
        if (!isobj(t)) {
            bad(r);
        }
        t->size = next(r);
        t->align = next(r);
        need(r, ",[");
        while (item(r, t->fields.len)) {
            Field *v = NEW(c, Field);
            need(r, "[");
            v->type = type(r);
            v->offset = next(r);
            v->bit = next(r);
            v->width = next(r);
            need(r, "]");
            push(c, &t->fields, v);
        }
        end(r);
        push(c, &m->layouts, t);
    }
    while (match(r, "[\"sig\",")) {
        dense(r, m->sigs.len);
        need(r, ",");
        Sig *s = ir_sig(m, match(r, "null") ? NULL : type(r));
        need(r, ",");
        types(r, &s->params);
        s->fixed = next(r);
        need(r, ",");
        s->variadic = boolean(r);
        end(r);
    }
    while (match(r, "[\"global\",")) {
        Name *n = definition(r);
        n->data = true;
        Global *g = n->global = NEW(c, Global);
        g->section = str(r);
        g->size = next(r);
        g->align = next(r);
        need(r, ",");
        g->init = bytes(r);
        need(r, ",[");
        while (item(r, g->fixes.len)) {
            Fix *v = NEW(c, Fix);
            need(r, "[");
            v->offset = id(r);
            need(r, ",");
            v->name = name(r);
            need(r, ",");
            v->addend = bits(r, 8);
            need(r, "]");
            push(c, &g->fixes, v);
        }
        end(r);
    }
    while (match(r, "[\"extern\",")) {
        Name *n = definition(r);
        n->sig = sig(r);
        need(r, ",");
        n->contract = name(r);
        n->data = same(n->contract->text, "C.data");
        end(r);
    }
    while (match(r, "[\"fn\",")) {
        function(r);
    }
    need(r, "[\"end\",");
    dense(r, r->lines);
    end(r);
    if (r->p != r->end) {
        bad(r);
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *v = m->names.data[j];
        if (!strncmp(v->text, ".C.", 3)) {
            Reader sub = {c, m, v->text + 3, v->text + strlen(v->text), 0};
            Name *n = name(&sub);
            need(&sub, ".");
            n->tentative = match(&sub, "1");
            if (!n->tentative) {
                need(&sub, "0");
            }
            n->tls = match(&sub, "1");
            if (!n->tls) {
                need(&sub, "0");
            }
            need(&sub, ".");
            n->model = sub.p;
        }
    }
    ir_check(m);
    Bytes canonical = ir_dump(m);
    if (buf.len != canonical.len || memcmp(buf.data, canonical.data, buf.len)) {
        bad(r);
    }
    return m;
}
