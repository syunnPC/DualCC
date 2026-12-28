/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"
#include <limits.h>

static void enumeration(Parser *p, Type *t) {
    int64_t next = 0;
    do {
        Token *name = name_token(p);
        if (take(p, "=")) {
            Ast *a = expression(p, 3);
            uint64_t x = widen(ice_value(p, a), a->type);
            if (x > INT32_MAX && (a->type->unsign || x < UINT64_MAX - INT32_MAX)) {
                fail(p->c, &name->loc, "enumerator out of int range");
            }
            next = x <= INT32_MAX ? (int64_t)x : -(int64_t)(0 - x);
        }
        if (next > INT32_MAX) {
            fail(p->c, &name->loc, "enumerator out of int range");
        }
        Symbol *s = NEW(p->c, Symbol);
        *s = (Symbol){.name = name->text,
                      .loc = name->loc,
                      .type = basic(p, TY_INT),
                      .storage = SC_ENUM,
                      .enum_value = (uint32_t)next++};
        bind(p, s);
        Member *m = NEW(p->c, Member);
        *m = (Member){
            .name = s->name, .loc = s->loc, .type = s->type, .offset = (size_t)s->enum_value};
        push(p->c, &t->members, m);
        set(p->c, &t->fields, m->name, m);
    } while (take(p, ",") && !at(p, "}"));
    t->align = t->size = 4;
}
static void field(Parser *p, Type *t, Member *m) {
    if (get(&t->fields, m->name)) {
        fail(p->c, &m->loc, "duplicate member '%s'", m->name);
    }
    set(p->c, &t->fields, m->name, m);
}
typedef struct {
    size_t start, size;
    unsigned used;
} Packing;
static void layout(Parser *p, Type *t, Member *m, Packing *pack) {
    Context *c = p->c;
    Type *base = m->type;
    size_t size = base->size, align = m->align;
    if (align > t->align) {
        t->align = align;
    }
    if (t->kind == TY_UNION) {
        if ((!m->bitfield || m->width) && size > t->size) {
            t->size = size;
        }
    } else if (m->bitfield && m->width) {
        if (pack->size != size || pack->used + m->width > size * 8) {
            pack->start = align_size(c, t->size, align);
            pack->size = size;
            pack->used = 0;
            t->size = add_size(c, pack->start, size);
        }
        m->offset = pack->start;
        m->bit = pack->used;
        pack->used += m->width;
    } else {
        pack->size = 0;
        m->offset = align_size(c, t->size, align);
        t->size = add_size(c, m->offset, m->bitfield ? 0 : size);
    }
    push(c, &t->members, m);
    t->has_const |= (base->qual & Q_CONST) || base->has_const;
    if (m->name) {
        field(p, t, m);
    } else if (!m->bitfield) {
        for (size_t i = 0; i < base->fields.cap; i++) {
            Member *inner = base->fields.table[i].value;
            if (!inner) {
                continue;
            }
            Member *copy = NEW(c, Member);
            *copy = *inner;
            copy->offset = add_size(c, m->offset, inner->offset);
            copy->type = qualified(c, inner->type, inner->type->qual | base->qual);
            field(p, t, copy);
        }
    }
}
static void members(Parser *p, Type *t, Token *start) {
    Packing pack = {0};
    while (!at(p, "}")) {
        if (at(p, "_Static_assert")) {
            static_assertion(p);
            continue;
        }
        if (t->flexible && t->kind == TY_STRUCT) {
            fail(p->c, &current(p)->loc, "flexible member must be last");
        }
        Spec s = specifiers(p);
        if (s.storage || s.thread_local || s.is_inline || s.noreturn) {
            fail(p->c, &start->loc, "invalid member specifier");
        }
        do {
            Token *pos = current(p);
            Decl d = {.type = s.type};
            bool anonymous = s.anonymous && at(p, ";") && record(s.type);
            if (!anonymous && !at(p, ":")) {
                d = declarator(p, s.type, true, false);
            }
            Type *base = d.type;
            Member *m = NEW(p->c, Member);
            m->type = base;
            m->loc = pos->loc;
            m->name = d.name ? d.name->text : NULL;
            if (take(p, ":")) {
                m->bitfield = true;
                size_t width = nonnegative(p, expression(p, 3));
                if (!integer(base) || s.align_spec ||
                    width > (base->kind == TY_BOOL ? 1 : base->size * 8) || (!width && m->name)) {
                    fail(p->c, &pos->loc, "invalid bit-field");
                }
                m->width = (unsigned)width;
            } else if (!m->name && !anonymous) {
                fail(p->c, &pos->loc, "missing member name");
            }
            if (!complete(base)) {
                if (base->kind != TY_ARRAY || t->kind == TY_UNION || !t->fields.len ||
                    !at(p, ";")) {
                    fail(p->c, &pos->loc, "invalid incomplete member");
                }
                t->flexible = true;
            }
            if (base->flexible) {
                if (t->kind == TY_STRUCT) {
                    fail(p->c, &pos->loc, "nested flexible member");
                }
                t->flexible = true;
            }
            m->align = s.align ? s.align : base->align;
            if (m->align < base->align) {
                fail(p->c, &pos->loc, "member alignment too small");
            }
            layout(p, t, m, &pack);
        } while (take(p, ","));
        expect(p, ";");
    }
    if (!t->fields.len) {
        fail(p->c, &start->loc, "aggregate has no named members");
    }
    t->size = align_size(p->c, t->size, t->align);
}
Type *aggregate(Parser *p, TypeKind kind, Token *start, bool *anonymous) {
    Token *id = identifier(current(p)) ? name_token(p) : NULL;
    bool definition = take(p, "{");
    if (!id && !definition) {
        fail(p->c, &start->loc, "expected tag or definition");
    }
    *anonymous = !id;
    Type *t = NULL;
    if (id) {
        t = definition || at(p, ";") ? get(&p->scope->tags, id->text) : tag_lookup(p, id->text);
    }
    if (t && t->kind != kind) {
        fail(p->c, &id->loc, "tag kind mismatch");
    }
    if (!t) {
        if (!definition && kind == TY_ENUM) {
            fail(p->c, &start->loc, "unknown enum tag");
        }
        t = NEW(p->c, Type);
        t->kind = kind;
        t->incomplete = true;
        if (id) {
            t->tag = id->text;
            set(p->c, &p->scope->tags, t->tag, t);
        }
        push(p->c, &p->unit->records, t);
    }
    if (!definition) {
        return t;
    }
    if (!t->incomplete || t->align) {
        fail(p->c, &start->loc, "tag redefinition");
    }
    t->align = 1;
    if (kind == TY_ENUM) {
        enumeration(p, t);
    } else {
        members(p, t, start);
    }
    expect(p, "}");
    t->incomplete = false;
    return t;
}
