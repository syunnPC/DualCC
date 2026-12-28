/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

static Ast *generic(Parser *p, Token *t) {
    expect(p, "(");
    Ast *control = value(p, expression(p, 2));
    Type *type = qualified(p->c, control->type, 0);
    expect(p, ",");
    Vec types = {0};
    Ast *selected = NULL, *otherwise = NULL;
    do {
        Token *start = current(p);
        if (take(p, "default")) {
            if (otherwise) {
                fail(p->c, &start->loc, "duplicate generic default");
            }
            expect(p, ":");
            otherwise = expression(p, 2);
        } else {
            Type *candidate = type_name(p);
            if (!complete(candidate)) {
                fail(p->c, &start->loc, "generic association requires complete object type");
            }
            for (size_t i = 0; i < types.len; i++) {
                if (compatible(candidate, types.data[i])) {
                    fail(p->c, &start->loc, "duplicate compatible generic type");
                }
            }
            push(p->c, &types, candidate);
            expect(p, ":");
            Ast *a = expression(p, 2);
            if (compatible(type, candidate)) {
                if (selected) {
                    fail(p->c, &t->loc, "ambiguous generic selection");
                }
                selected = a;
            }
        }
    } while (take(p, ","));
    expect(p, ")");
    if (!selected && !otherwise) {
        fail(p->c, &t->loc, "no matching generic association");
    }
    return selected ? selected : otherwise;
}
static Ast *primary(Parser *p) {
    Context *c = p->c;
    Token *t = current(p);
    if (take(p, "(")) {
        Ast *a = expression(p, 1);
        expect(p, ")");
        return a;
    }
    if (take(p, "_Generic")) {
        return generic(p, t);
    }
    if (t->kind == TK_STRING) {
        size_t start = p->pos;
        while (current(p)->kind == TK_STRING) {
            p->pos++;
        }
        size_t n = p->pos - start;
        Token **list = alloc_array(c, n, sizeof *list);
        for (size_t i = 0; i < n; i++) {
            list[i] = p->tokens.data[start + i];
        }
        Type *elem = NULL;
        Bytes b = strings(c, list, n, &elem);
        Ast *a = node(p, AST_STRING, t, array_of(c, elem, b.len / elem->size));
        a->bytes = b;
        a->static_duration = true;
        a->lvalue = true;
        push(c, &p->unit->literals, a);
        return a;
    }
    if (t->kind == TK_CHAR || t->kind == TK_NUM) {
        p->pos++;
        return literal(p, t, t->kind == TK_CHAR ? character(c, t) : number(c, t, false));
    }
    if (identifier(t)) {
        if (!strncmp(t->text, "__dualcc_", 9)) {
            Ast *builtin = intrinsic(p, t);
            if (builtin) {
                return builtin;
            }
        }
        p->pos++;
        Symbol *s = lookup(p, t->text);
        if (!s || s->storage == SC_TYPEDEF) {
            fail(c, &t->loc, "undeclared identifier '%s'", t->raw);
        }
        if (s->storage == SC_ENUM) {
            return literal(p, t, (Number){s->type, s->enum_value});
        }
        s->used = true;
        if (p->function && s->linkage == LINK_INTERNAL) {
            p->function->inline_violation = &t->loc;
        }
        Ast *a = node(p, AST_NAME, t, s->type);
        a->symbol = s;
        a->lvalue = s->type->kind != TY_FUNC;
        return a;
    }
    fail(c, &t->loc, "expected expression, found '%s'", t->raw);
}
static Ast *call(Parser *p, Token *t, Ast *a) {
    a = value(p, a);
    if (a->type->kind != TY_PTR || a->type->base->kind != TY_FUNC) {
        fail(p->c, &t->loc, "called object is not a function");
    }
    Type *f = a->type->base;
    if (f->base->kind != TY_VOID && !complete(f->base)) {
        fail(p->c, &t->loc, "incomplete function result");
    }
    Ast *r = node(p, AST_CALL, t, qualified(p->c, f->base, 0));
    r->left = a;
    if (!at(p, ")")) {
        do {
            Ast *arg = expression(p, 2);
            if (f->prototype && r->items.len < f->params.len) {
                Symbol *param = f->params.data[r->items.len];
                if (!complete(param->type)) {
                    fail(p->c, &arg->token->loc, "incomplete parameter");
                }
                arg = assign_to(p, param->type, arg);
            } else {
                if (f->prototype && !f->variadic) {
                    fail(p->c, &t->loc, "too many function arguments");
                }
                arg = promotion(p, arg);
                if (!complete(arg->type)) {
                    fail(p->c, &arg->token->loc, "incomplete argument");
                }
                if (arg->type->kind == TY_FLOAT) {
                    arg = convert(p, arg, basic(p, TY_DOUBLE));
                }
            }
            push(p->c, &r->items, arg);
        } while (take(p, ","));
    }
    expect(p, ")");
    if (f->prototype && r->items.len < f->params.len) {
        fail(p->c, &t->loc, "too few function arguments");
    }
    return r;
}
static Ast *postfix(Parser *p, Ast *a) {
    for (;;) {
        Token *t = current(p);
        if (take(p, "[")) {
            Ast *index = expression(p, 1);
            expect(p, "]");
            Token *add = synthetic(p->c, t->loc, TK_PUNCT, "+");
            Ast *sum = binary(p, add, a, index);
            if (sum->type->kind != TY_PTR) {
                fail(p->c, &t->loc, "subscript requires pointer and integer");
            }
            a = unary_op(p, synthetic(p->c, t->loc, TK_PUNCT, "*"), sum, false);
        } else if (take(p, "(")) {
            a = call(p, t, a);
        } else if (take(p, ".") || take(p, "->")) {
            if (is(t, "->")) {
                a = unary_op(p, synthetic(p->c, t->loc, TK_PUNCT, "*"), a, false);
            }
            Token *id = name_token(p);
            Type *type = a->type;
            if (!record(type) || !complete(type)) {
                fail(p->c, &t->loc, "member access requires complete struct or union");
            }
            Member *m = get(&type->fields, id->text);
            if (!m) {
                fail(p->c, &id->loc, "unknown member '%s'", id->text);
            }
            Ast *r = node(p, AST_MEMBER, t, qualified(p->c, m->type, type->qual | m->type->qual));
            r->member = m;
            r->left = a;
            r->lvalue = a->lvalue;
            a = r;
        } else if (take(p, "++") || take(p, "--")) {
            a = unary_op(p, t, a, true);
        } else {
            return a;
        }
    }
}
static bool parenthesized_type(Parser *p) {
    if (!at(p, "(")) {
        return false;
    }
    p->pos++;
    bool yes = type_start(p);
    p->pos--;
    return yes;
}
static Ast *compound(Parser *p, Token *t, Type *type) {
    if (type->kind == TY_FUNC || type->kind == TY_VOID) {
        fail(p->c, &t->loc, "invalid compound literal type");
    }
    Ast *a = node(p, AST_COMPOUND, t, type);
    a->lvalue = true;
    a->static_duration = file_scope(p);
    a->init = initializer(p, &a->type, a->static_duration);
    if (file_scope(p)) {
        push(p->c, &p->unit->literals, a);
    }
    return postfix(p, a);
}
static Ast *prefix(Parser *p, bool allow_cast) {
    Token *t = current(p);
    if (take(p, "sizeof") || take(p, "_Alignof")) {
        bool align = is(t, "_Alignof");
        Type *type;
        Ast *operand = NULL;
        if (parenthesized_type(p)) {
            p->pos++;
            type = type_name(p);
            expect(p, ")");
            if (!align && at(p, "{")) {
                operand = compound(p, t, type);
            }
        } else {
            if (align) {
                fail(p->c, &t->loc, "_Alignof requires a type name");
            }
            operand = prefix(p, false);
            type = operand->type;
        }
        if (operand) {
            type = operand->type;
        }
        if (!complete(type) || (operand && bit_field(operand))) {
            fail(p->c, &t->loc, "invalid operand of '%s'", t->text);
        }
        return literal(p, t, (Number){basic(p, TY_ULONG), align ? type->align : type->size});
    }
    if (parenthesized_type(p)) {
        p->pos++;
        Type *type = type_name(p);
        expect(p, ")");
        if (at(p, "{")) {
            return compound(p, t, type);
        }
        if (!allow_cast) {
            fail(p->c, &t->loc, "expected unary expression");
        }
        Ast *a = value(p, prefix(p, true));
        if (type->kind != TY_VOID && (!complete(type) || !scalar(type) || !scalar(a->type) ||
                                      (floating(type) && a->type->kind == TY_PTR) ||
                                      (type->kind == TY_PTR && floating(a->type)))) {
            fail(p->c, &t->loc, "invalid cast");
        }
        Ast *r = node(p, AST_CAST, t, qualified(p->c, type, 0));
        r->left = a;
        r->op = "cast";
        return r;
    }
    if (take(p, "++") || take(p, "--") || take(p, "&") || take(p, "*") || take(p, "+") ||
        take(p, "-") || take(p, "!") || take(p, "~")) {
        return unary_op(p, t, prefix(p, !is(t, "++") && !is(t, "--")), false);
    }
    return postfix(p, primary(p));
}
static bool assignment_op(Token *t) {
    static const char *const names[] = {
        "=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="};
    for (size_t i = 0; i < sizeof names / sizeof *names; i++) {
        if (is(t, names[i])) {
            return true;
        }
    }
    return false;
}
Ast *expression(Parser *p, int min) {
    Ast *left = prefix(p, true);
    for (;;) {
        Token *op = current(p);
        int level = precedence(op->text);
        if (!level && assignment_op(op)) {
            level = 2;
        }
        if (level < min) {
            return left;
        }
        p->pos++;
        if (level == 2) {
            left = assignment(p, op, left, expression(p, 2));
        } else if (level == 3) {
            Ast *b = expression(p, 1);
            expect(p, ":");
            left = conditional(p, op, left, b, expression(p, 3));
        } else {
            left = binary(p, op, left, expression(p, level + 1));
        }
    }
}
