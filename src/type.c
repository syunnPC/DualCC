/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/ast.h"

Type *primitive(Context *c, TypeKind k) {
    static const unsigned char sizes[] = {0, 1, 1, 1, 1, 2, 2, 4, 4, 8, 8, 8, 8, 4, 8, 8};
    if (!c->primitives) {
        Type *types = alloc_array(c, TY_LDOUBLE + 1, sizeof *types);
        for (int i = TY_VOID; i <= TY_LDOUBLE; i++) {
            types[i] = (Type){.kind = (TypeKind)i,
                              .size = sizes[i],
                              .align = sizes[i],
                              .incomplete = i == TY_VOID,
                              .unsign = i == TY_BOOL || i == TY_UCHAR || i == TY_USHORT ||
                                        i == TY_UINT || i == TY_ULONG || i == TY_ULLONG};
        }
        c->primitives = types;
    }
    return (Type *)c->primitives + k;
}
Type *pointer(Context *c, Type *base) {
    Type *t = NEW(c, Type);
    *t = (Type){.kind = TY_PTR, .base = base, .size = 8, .align = 8, .unsign = true};
    return t;
}
Type *array_of(Context *c, Type *base, size_t count) {
    Type *t = NEW(c, Type);
    *t = (Type){.kind = TY_ARRAY,
                .base = base,
                .size = mul_size(c, count, base->size),
                .align = base->align,
                .count = count,
                .incomplete = !count,
                .has_const = base->has_const || (base->qual & Q_CONST)};
    return t;
}
Type *canonical(Type *t) {
    return t->origin ? t->origin : t;
}
Type *qualified(Context *c, Type *base, unsigned q) {
    if (base->kind == TY_ARRAY && q) {
        return array_of(c, qualified(c, base->base, base->base->qual | q), base->count);
    }
    if (base->qual == q) {
        return base;
    }
    Type *t = NEW(c, Type);
    *t = *canonical(base);
    t->origin = canonical(base);
    t->qual = q;
    return t;
}
bool record(Type *t) {
    return t->kind == TY_STRUCT || t->kind == TY_UNION;
}
bool integer(Type *t) {
    return (t->kind >= TY_BOOL && t->kind <= TY_ULLONG) || t->kind == TY_ENUM;
}
bool floating(Type *t) {
    return t->kind >= TY_FLOAT && t->kind <= TY_LDOUBLE;
}
bool arithmetic(Type *t) {
    return integer(t) || floating(t);
}
bool scalar(Type *t) {
    return arithmetic(t) || t->kind == TY_PTR;
}
bool complete(Type *t) {
    if (t->origin && t->incomplete && !t->origin->incomplete) {
        unsigned q = t->qual;
        Type *o = t->origin;
        *t = *o;
        t->origin = o;
        t->qual = q;
    }
    return !t->incomplete && t->kind != TY_FUNC;
}
Type *promote(Context *c, Type *t) {
    if (t->kind == TY_ENUM || t->kind < TY_INT) {
        return primitive(c, TY_INT);
    }
    return qualified(c, t, 0);
}
Type *usual(Context *c, Type *a, Type *b) {
    if (floating(a) || floating(b)) {
        return primitive(c, floating(a) && (!floating(b) || a->kind > b->kind) ? a->kind : b->kind);
    }
    a = promote(c, a);
    b = promote(c, b);
    if (a->kind < b->kind) {
        Type *tmp = a;
        a = b;
        b = tmp;
    }
    if (a->unsign || !b->unsign || a->size > b->size) {
        return a;
    }
    return primitive(c, (TypeKind)(a->kind + 1));
}

typedef struct Pair Pair;
struct Pair {
    Type *a, *b;
    const Pair *next;
};
static bool equal(Type *a, Type *b, bool external, bool top, const Pair *seen);
static TypeKind default_kind(Type *t) {
    if (t->kind == TY_FLOAT) {
        return TY_DOUBLE;
    }
    if (t->kind == TY_ENUM || t->kind < TY_INT) {
        return TY_INT;
    }
    return t->kind;
}
static bool signatures(Type *a, Type *b, bool external, const Pair *seen) {
    if (!equal(a->base, b->base, external, false, seen)) {
        return false;
    }
    if (!a->prototype && !b->prototype) {
        return true;
    }
    if (!a->prototype) {
        Type *tmp = a;
        a = b;
        b = tmp;
    }
    if (!b->prototype) {
        if (a->variadic || (b->old_style && b->params.len != a->params.len)) {
            return false;
        }
        for (size_t i = 0; i < a->params.len; i++) {
            Symbol *l = a->params.data[i], *r = b->old_style ? b->params.data[i] : l;
            TypeKind k = default_kind(r->type);
            if (k != r->type->kind) {
                if (l->type->kind != k && !(k == TY_INT && l->type->kind == TY_ENUM)) {
                    return false;
                }
            } else if (!equal(l->type, r->type, external, true, seen)) {
                return false;
            }
        }
        return true;
    }
    if (a->variadic != b->variadic || a->params.len != b->params.len) {
        return false;
    }
    for (size_t i = 0; i < a->params.len; i++) {
        Symbol *l = a->params.data[i], *r = b->params.data[i];
        if (!equal(l->type, r->type, external, true, seen)) {
            return false;
        }
    }
    return true;
}
static bool equal(Type *a, Type *b, bool external, bool top, const Pair *seen) {
    if (a == b) {
        return true;
    }
    if (!top && a->qual != b->qual) {
        return false;
    }
    a = canonical(a);
    b = canonical(b);
    if (a == b) {
        return true;
    }
    if (a->kind != b->kind) {
        return (a->kind == TY_ENUM && b->kind == TY_INT) ||
               (b->kind == TY_ENUM && a->kind == TY_INT);
    }
    if (a->kind == TY_PTR) {
        return equal(a->base, b->base, external, false, seen);
    }
    if (a->kind == TY_ARRAY) {
        return (!a->count || !b->count || a->count == b->count) &&
               equal(a->base, b->base, external, false, seen);
    }
    if (a->kind == TY_FUNC) {
        return signatures(a, b, external, seen);
    }
    if (!record(a) && a->kind != TY_ENUM) {
        return true;
    }
    if (!external) {
        return false;
    }
    if ((a->tag || b->tag) && (!a->tag || !b->tag || !same(a->tag, b->tag))) {
        return false;
    }
    if (a->incomplete || b->incomplete) {
        return true;
    }
    for (const Pair *p = seen; p; p = p->next) {
        if (p->a == a && p->b == b) {
            return true;
        }
    }
    Pair here = {a, b, seen};
    if (a->members.len != b->members.len || a->size != b->size || a->align != b->align) {
        return false;
    }
    for (size_t i = 0; i < a->members.len; i++) {
        Member *x = a->members.data[i], *y = b->members.data[i];
        if ((a->kind == TY_UNION || a->kind == TY_ENUM) && x->name) {
            y = get(&b->fields, x->name);
        }
        if (!y || x->offset != y->offset || x->bit != y->bit || x->width != y->width ||
            x->bitfield != y->bitfield) {
            return false;
        }
        if ((x->name || y->name) && (!x->name || !y->name || !same(x->name, y->name))) {
            return false;
        }
        if (!equal(x->type, y->type, external, false, &here)) {
            return false;
        }
    }
    return true;
}
bool compatible(Type *a, Type *b) {
    return equal(a, b, false, false, NULL);
}
bool compatible_external(Type *a, Type *b) {
    return equal(a, b, true, false, NULL);
}
Type *composite(Context *c, Type *a, Type *b) {
    if (a == b) {
        return a;
    }
    if (a->kind == TY_ARRAY) {
        return array_of(c, composite(c, a->base, b->base), b->count ? b->count : a->count);
    }
    if (a->kind == TY_PTR) {
        return qualified(c, pointer(c, composite(c, a->base, b->base)), a->qual);
    }
    if (a->kind == TY_FUNC) {
        Type *t = NEW(c, Type);
        *t = b->prototype || !a->prototype ? *b : *a;
        t->base = composite(c, a->base, b->base);
        if (a->prototype && b->prototype) {
            t->params = (Vec){0};
            for (size_t i = 0; i < b->params.len; i++) {
                Symbol *pa = a->params.data[i], *pb = b->params.data[i], *param = NEW(c, Symbol);
                *param = *pb;
                param->type = composite(c, pa->type, pb->type);
                push(c, &t->params, param);
            }
        }
        return t;
    }
    if (record(a) && !a->incomplete && b->incomplete) {
        return a;
    }
    return b;
}
