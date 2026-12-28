/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/ir.h"
#include <inttypes.h>
#include <stdarg.h>
typedef struct {
    Context *c;
    Bytes data;
    size_t lines;
} Out;
static void print(Out *o, const char *fmt, ...) {
    char buf[256];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof buf, fmt, ap);
    va_end(ap);
    if (n < 0 || (size_t)n >= sizeof buf) {
        fail(o->c, NULL, "invalid IR token");
    }
    put_bytes(o->c, &o->data, buf, (size_t)n);
}
static void eol(Out *o) {
    print(o, "]\n");
    o->lines++;
}
static void bytes(Out *o, const void *data, size_t n) {
    const unsigned char *p = data;
    const char *hex = "0123456789abcdef";
    print(o, "\"");
    for (size_t j = 0; j < n; j++) {
        char pair[2] = {hex[p[j] >> 4], hex[p[j] & 15]};
        put_bytes(o->c, &o->data, pair, 2);
    }
    print(o, "\"");
}
static void number_id(Out *o, size_t id) {
    if (id == NONE) {
        print(o, "null");
    } else {
        print(o, "%zu", id);
    }
}
static void type(Out *o, IRType *t) {
    if (!t) {
        print(o, "null");
    } else if (isobj(t)) {
        print(o, "[\"obj\",%zu]", t->id);
    } else {
        print(o, "\"%s\"", t->code);
    }
}
static void types(Out *o, Vec *v) {
    print(o, "[");
    for (size_t j = 0; j < v->len; j++) {
        if (j) {
            print(o, ",");
        }
        type(o, v->data[j]);
    }
    print(o, "]");
}
const char *const forms[] = {"dv",   "da",   "dak", "dnk",  "sda",  "sda", "sdab", "sdab",
                             "sdab", "sdab", "dab", "dabt", "abwt", "dab", "dab",  "Dgnr",
                             "Dgar", "dyr",  "a",   "dau",  "ab",   "a",   "sda",  "dab",
                             "ab",   "a",    "abd", "abe",  "ar",   "A",   "a",    ""};
_Static_assert(sizeof forms / sizeof *forms == OP_COUNT, "missing DCC1 operand schema");
static void instruction(Out *o, Function *f, Ins *i, size_t id) {
    print(o, "[\"i\",%zu,\"%s\"", id, opcode[i->op]);
    for (const char *p = forms[i->op]; *p; p++) {
        print(o, ",");
        switch (*p) {
            case 's':
                print(o, "\"%s\"", i->sub);
                break;
            case 'd':
            case 'D':
                number_id(o, i->d);
                break;
            case 'a':
            case 'A':
                number_id(o, i->a);
                break;
            case 'b':
                number_id(o, i->b);
                break;
            case 'g':
                number_id(o, i->sig->id);
                break;
            case 'n':
                number_id(o, i->name->id);
                break;
            case 'k':
                print(o, "\"%016" PRIx64 "\"", i->value);
                break;
            case 'v':
                print(o, "\"%0*" PRIx64 "\"", (int)(2 * regtype(f, i->d)->size), i->value);
                break;
            case 'w':
                number_id(o, i->value >> 1);
                break;
            case 't':
                print(o, "%s", i->value & 1 ? "true" : "false");
                break;
            case 'u':
                type(o, i->type);
                break;
            case 'y':
                print(o, "\"%s\"", syscalls[i->value].key);
                break;
            case 'r':
            case 'e':
                print(o, "[");
                for (size_t j = 0; j < i->args.len; j++) {
                    if (j) {
                        print(o, ",");
                    }
                    if (*p == 'r') {
                        number_id(o, arg(i, j));
                    } else {
                        Edge *e = i->args.data[j];
                        print(o, "[\"%0*" PRIx64 "\",%zu]", (int)(2 * regtype(f, i->a)->size),
                              e->value, e->label);
                    }
                }
                print(o, "]");
                break;
        }
    }
    eol(o);
}
static void function(Out *o, Function *f) {
    print(o, "[\"fn\",%zu,%zu,", f->name->id, f->name->sig->id);
    types(o, &f->regs);
    print(o, ",[");
    for (size_t j = 0; j < f->objects.len; j++) {
        Object *v = f->objects.data[j];
        print(o, "%s[%zu,%zu]", j ? "," : "", v->size, v->align);
    }
    print(o, "],[");
    for (size_t j = 0; j < f->params.len; j++) {
        Binding *v = f->params.data[j];
        print(o, "%s[\"%s\",%zu]", j ? "," : "", v->object ? "obj" : "reg", v->id);
    }
    print(o, "]");
    eol(o);
    for (size_t j = 0; j < f->blocks.len; j++) {
        Block *b = f->blocks.data[j];
        print(o, "[\"block\",%zu", j);
        eol(o);
        for (size_t z = 0; z < b->ins.len; z++) {
            instruction(o, f, b->ins.data[z], z);
        }
    }
    print(o, "[\"endfn\"");
    eol(o);
}
Bytes ir_dump(Module *m) {
    Out output = {.c = m->c}, *o = &output;
    print(o, "[\"dcc-ir\",1,\"%s\",\"%s\",\"lp64\",", m->os, m->kind);
    number_id(o, m->entry ? m->entry->id : NONE);
    eol(o);
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        print(o, "[\"name\",%zu,", j);
        bytes(o, n->text, strlen(n->text));
        eol(o);
    }
    for (size_t j = 0; j < m->layouts.len; j++) {
        IRType *t = m->layouts.data[j];
        print(o, "[\"layout\",%zu,\"%s\",%zu,%zu,[", j, t->code, t->size, t->align);
        for (size_t z = 0; z < t->fields.len; z++) {
            Field *v = t->fields.data[z];
            print(o, "%s[", z ? "," : "");
            type(o, v->type);
            print(o, ",%zu,%zu,%zu]", v->offset, v->bit, v->width);
        }
        print(o, "]");
        eol(o);
    }
    for (size_t j = 0; j < m->sigs.len; j++) {
        Sig *s = m->sigs.data[j];
        print(o, "[\"sig\",%zu,", j);
        type(o, s->result);
        print(o, ",");
        types(o, &s->params);
        print(o, ",%zu,%s", s->fixed, s->variadic ? "true" : "false");
        eol(o);
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        Global *g = n->global;
        if (!g) {
            continue;
        }
        print(o, "[\"global\",%zu,\"%s\",%zu,%zu,", j, g->section, g->size, g->align);
        bytes(o, g->init.data, g->init.len);
        print(o, ",[");
        for (size_t z = 0; z < g->fixes.len; z++) {
            Fix *v = g->fixes.data[z];
            print(o, "%s[%zu,%zu,\"%016" PRIx64 "\"]", z ? "," : "", v->offset, v->name->id,
                  v->addend);
        }
        print(o, "]");
        eol(o);
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (n->contract) {
            print(o, "[\"extern\",%zu,%zu,%zu", j, n->sig->id, n->contract->id);
            eol(o);
        }
    }
    for (size_t j = 0; j < m->names.len; j++) {
        Name *n = m->names.data[j];
        if (n->fn) {
            function(o, n->fn);
        }
    }
    print(o, "[\"end\",%zu", o->lines);
    eol(o);
    return o->data;
}
