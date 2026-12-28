/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

static bool aggregate_type(Type *t) {
    return record(t) || t->kind == TY_ARRAY;
}
static bool string_target(Type *t, Ast *a) {
    if (a->kind != AST_STRING || t->kind != TY_ARRAY) {
        return false;
    }
    TypeKind k = t->base->kind, source = a->type->base->kind;
    return k == source || (source == TY_CHAR && (k == TY_UCHAR || k == TY_SCHAR));
}
static bool aggregate_literal(Parser *p, Type *t, Ast *a) {
    return a->kind == AST_COMPOUND && aggregate_type(t) &&
           compatible(qualified(p->c, t, 0), qualified(p->c, a->type, 0));
}
static void constant_children(Parser *p, Init *init) {
    Ast *a = init->value;
    if (a && a->kind != AST_STRING) {
        if (a->kind == AST_LOAD && record(a->type)) {
            a = a->left;
        }
        if (aggregate_literal(p, init->type, a)) {
            init->value = a;
            if (!a->static_duration) {
                constant_children(p, a->init);
            }
        } else {
            init->constant = evaluate(p->c, init->value, false);
        }
    }
    for (size_t j = 0; j < init->children.len; j++) {
        constant_children(p, init->children.data[j]);
    }
}
static void store(Parser *p, Init *slot, Ast *a, bool constant) {
    Type *t = slot->type;
    slot->children.len = slot->child_limit = 0;
    if (constant && aggregate_literal(p, t, a)) {
        if (t->kind == TY_ARRAY && !t->count) {
            slot->type = a->type;
        }
        slot->value = a;
        constant_children(p, slot);
        return;
    }
    if (string_target(t, a)) {
        if (!t->count) {
            slot->type = array_of(p->c, t->base, a->type->count);
        } else if (t->count < a->type->count - 1) {
            fail(p->c, &a->token->loc, "string initializer too long");
        }
        slot->value = a;
        return;
    }
    if (t->kind == TY_ARRAY) {
        fail(p->c, &a->token->loc, "array initializer requires braces or string");
    }
    slot->value = assign_to(p, t, a);
    if (constant) {
        slot->constant = evaluate(p->c, slot->value, false);
    }
}
static size_t following(Type *t, size_t index) {
    if (t->kind == TY_ARRAY) {
        return !t->count || index < t->count ? index : SIZE_MAX;
    }
    if (t->kind == TY_UNION && index) {
        return SIZE_MAX;
    }
    for (; index < t->members.len; index++) {
        Member *m = t->members.data[index];
        if (m->type->kind == TY_ARRAY && !m->type->count) {
            return SIZE_MAX;
        }
        if (!m->bitfield || m->name) {
            return index;
        }
    }
    return SIZE_MAX;
}
/* A later designator can replace part of a compound literal. Copy the
   literal's sparse tree so overrides do not mutate the original object. */
static void copy_children(Context *c, Init *to, Init *from, size_t base) {
    to->child_limit = from->child_limit;
    to->children = (Vec){0};
    for (size_t i = 0; i < from->children.len; i++) {
        Init *src = from->children.data[i], *dst = NEW(c, Init);
        *dst = *src;
        dst->offset = add_size(c, base, src->offset);
        copy_children(c, dst, src, base);
        push(c, &to->children, dst);
    }
}
/* Paths name actual subobjects, including anonymous members. Sparse children
   make the omitted zero-initialized range independent of its byte length. */
static Init *descend(Parser *p, Vec *path, size_t index) {
    Context *c = p->c;
    Init *parent = last(path);
    if (parent->value && parent->value->kind == AST_COMPOUND) {
        Init *literal = parent->value->init;
        copy_children(c, parent, literal, parent->offset);
        parent->value = literal->value;
    }
    Type *type = parent->type;
    Member *member = NULL;
    Type *child;
    size_t offset;
    if (type->kind == TY_ARRAY) {
        if (index == SIZE_MAX || (type->count && index >= type->count)) {
            fail(c, &current(p)->loc, "array designator out of bounds");
        }
        child = type->base;
        offset = mul_size(c, index, child->size);
    } else {
        if (index >= type->members.len) {
            fail(c, &current(p)->loc, "too many initializers");
        }
        member = type->members.data[index];
        child = member->type;
        offset = member->offset;
        if (!complete(child)) {
            fail(c, &current(p)->loc, "cannot initialize flexible array member");
        }
    }
    /* Sequential initializers cannot revisit an earlier designator. */
    if (index >= parent->child_limit) {
        parent->child_limit = add_size(c, index, 1);
    } else {
        for (size_t i = 0; i < parent->children.len; i++) {
            Init *existing = parent->children.data[i];
            if (existing->index == index) {
                push(c, path, existing);
                return existing;
            }
        }
    }
    if (type->kind == TY_UNION) {
        parent->children.len = 0;
        parent->value = NULL;
    }
    Init *slot = NEW(c, Init);
    *slot = (Init){.type = child,
                   .index = index,
                   .offset = add_size(c, parent->offset, offset),
                   .member = member};
    push(c, &parent->children, slot);
    push(c, path, slot);
    return slot;
}
static void designate_member(Parser *p, Vec *path, Token *id) {
    Init *parent = last(path);
    Type *t = parent->type;
    if (!record(t)) {
        fail(p->c, &id->loc, "member designator on non-aggregate");
    }
    for (size_t i = 0; i < t->members.len; i++) {
        Member *m = t->members.data[i];
        if (m->name && is(id, m->name)) {
            descend(p, path, i);
            return;
        }
        if (!m->name && record(m->type) && get(&m->type->fields, id->text)) {
            descend(p, path, i);
            designate_member(p, path, id);
            return;
        }
    }
    fail(p->c, &id->loc, "unknown member '%s'", id->text);
}
static void designator(Parser *p, Vec *path) {
    path->len = 1;
    do {
        if (take(p, ".")) {
            designate_member(p, path, name_token(p));
        } else {
            expect(p, "[");
            Init *obj = last(path);
            if (obj->type->kind != TY_ARRAY) {
                fail(p->c, &current(p)->loc, "index designator on non-array");
            }
            size_t index = nonnegative(p, expression(p, 3));
            expect(p, "]");
            descend(p, path, index);
        }
    } while (at(p, ".") || at(p, "["));
    expect(p, "=");
}
static bool advance(Parser *p, Vec *path) {
    while (path->len > 1) {
        Init *prev = pop(path), *parent = last(path);
        size_t next = following(parent->type, add_size(p->c, prev->index, 1));
        if (next != SIZE_MAX) {
            descend(p, path, next);
            return true;
        }
    }
    return false;
}
static void braced(Parser *p, Init *root, bool constant) {
    expect(p, "{");
    root->value = NULL;
    root->children.len = root->child_limit = 0;
    Type *t = root->type;
    if (!aggregate_type(t)) {
        store(p, root, expression(p, 2), constant);
        take(p, ",");
        expect(p, "}");
        return;
    }
    Vec path = {0};
    push(p->c, &path, root);
    bool first = true;
    do {
        if (at(p, ".") || at(p, "[")) {
            designator(p, &path);
        } else if (first && t->kind == TY_ARRAY && current(p)->kind == TK_STRING &&
                   t->base->kind != TY_PTR && integer(t->base)) {
            Ast *s = expression(p, 2);
            store(p, root, s, constant);
            take(p, ",");
            expect(p, "}");
            return;
        } else if (first) {
            descend(p, &path, following(t, 0));
        } else if (!advance(p, &path)) {
            fail(p->c, &current(p)->loc, "too many initializers");
        }
        first = false;
        Init *slot = last(&path);
        if (at(p, "{")) {
            braced(p, slot, constant);
        } else {
            Ast *a = expression(p, 2);
            while (aggregate_type(slot->type) && !string_target(slot->type, a) &&
                   !(constant && aggregate_literal(p, slot->type, a)) &&
                   !(record(slot->type) &&
                     compatible(qualified(p->c, slot->type, 0), qualified(p->c, a->type, 0)))) {
                slot = descend(p, &path, following(slot->type, 0));
            }
            store(p, slot, a, constant);
        }
    } while (take(p, ",") && !at(p, "}"));
    expect(p, "}");
    if (t->kind == TY_ARRAY && !t->count) {
        size_t count = 0;
        for (size_t i = 0; i < root->children.len; i++) {
            Init *child = root->children.data[i];
            if (child->index >= count) {
                count = add_size(p->c, child->index, 1);
            }
        }
        root->type = array_of(p->c, t->base, count);
    }
}
Init *initializer(Parser *p, Type **type, bool constant) {
    Init *root = NEW(p->c, Init);
    root->type = *type;
    if (!complete(*type) && (*type)->kind != TY_ARRAY) {
        fail(p->c, &current(p)->loc, "initializer for incomplete type");
    }
    if (at(p, "{")) {
        braced(p, root, constant);
    } else {
        store(p, root, expression(p, 2), constant);
    }
    *type = root->type;
    return root;
}
