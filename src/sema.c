/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

bool bit_field(Ast *a) {
    return a->kind == AST_MEMBER && a->member->bitfield;
}
static void modifiable(Parser *p, Ast *a) {
    Type *t = a->type;
    if (!a->lvalue || !complete(t) || t->kind == TY_ARRAY || (t->qual & Q_CONST) || t->has_const) {
        fail(p->c, &a->token->loc, "expected modifiable lvalue");
    }
}
static Ast *wrap(Parser *p, Ast *a, AstKind kind, Type *type) {
    Ast *result = node(p, kind, a->token, type);
    result->left = a;
    return result;
}
Ast *convert(Parser *p, Ast *a, Type *type) {
    return a->type == type ? a : wrap(p, a, AST_CAST, type);
}
Ast *value(Parser *p, Ast *a) {
    Type *t = a->type;
    if (t->kind == TY_ARRAY || t->kind == TY_FUNC) {
        return wrap(p, a, AST_DECAY, pointer(p->c, t->kind == TY_ARRAY ? t->base : t));
    }
    if (a->lvalue) {
        if (!complete(t)) {
            fail(p->c, &a->token->loc, "use of incomplete object");
        }
        return wrap(p, a, AST_LOAD, qualified(p->c, t, 0));
    }
    return a;
}
Ast *promotion(Parser *p, Ast *a) {
    Ast *v = value(p, a);
    if (!integer(v->type)) {
        return v;
    }
    Type *t = promote(p->c, v->type);
    Ast *field = v->kind == AST_LOAD ? v->left : a;
    if (bit_field(field) && field->member->width < 32) {
        t = basic(p, TY_INT);
    }
    return convert(p, v, t);
}
Ast *condition_expr(Parser *p, Ast *a) {
    a = value(p, a);
    if (!scalar(a->type)) {
        fail(p->c, &a->token->loc, "expected scalar condition");
    }
    return a;
}
static bool constant_form(Ast *a) {
    switch (a->kind) {
        case AST_NUMBER:
            return true;
        case AST_CAST:
        case AST_UNARY:
            return constant_form(a->left);
        case AST_BINARY:
            return constant_form(a->left) && constant_form(a->right);
        case AST_COND:
            return constant_form(a->left) && constant_form(a->right) && constant_form(a->third);
        default:
            return false;
    }
}
static bool zero(Parser *p, Ast *a) {
    if (a->kind == AST_CAST && a->type->kind == TY_PTR && a->type->base->kind == TY_VOID) {
        a = a->left;
        if (!constant_form(a)) {
            return false;
        }
    }
    return integer(a->type) && !ice_value(p, a);
}
static bool ptr_compatible(Parser *p, Type *a, Type *b, bool allow_void) {
    if (a->kind != TY_PTR || b->kind != TY_PTR) {
        return false;
    }
    Type *x = a->base, *y = b->base;
    if (allow_void && (x->kind == TY_VOID || y->kind == TY_VOID)) {
        return x->kind != TY_FUNC && y->kind != TY_FUNC;
    }
    return compatible(qualified(p->c, x, 0), qualified(p->c, y, 0));
}
Ast *assign_to(Parser *p, Type *dest, Ast *src) {
    src = value(p, src);
    Type *t = src->type;
    dest = qualified(p->c, dest, 0);
    if (arithmetic(dest) && arithmetic(t)) {
        return convert(p, src, dest);
    }
    if (dest->kind == TY_BOOL && scalar(t)) {
        return convert(p, src, dest);
    }
    if (record(dest) && compatible(dest, t)) {
        return src;
    }
    if (dest->kind == TY_PTR) {
        if ((ptr_compatible(p, dest, t, true) && !(t->base->qual & ~dest->base->qual)) ||
            zero(p, src)) {
            return convert(p, src, dest);
        }
    }
    fail(p->c, &src->token->loc, "incompatible assignment or argument");
}
static bool register_object(Ast *a) {
    while (a->kind == AST_MEMBER) {
        a = a->left;
    }
    return a->kind == AST_NAME && a->symbol->storage == SC_REGISTER;
}
Ast *unary_op(Parser *p, Token *op, Ast *a, bool postfix) {
    Ast *u = node(p, AST_UNARY, op, NULL);
    u->op = op->text;
    Type *t = a->type;
    if (is(op, "&")) {
        if ((!a->lvalue && t->kind != TY_FUNC && !(a->kind == AST_UNARY && same(a->op, "*"))) ||
            bit_field(a) || register_object(a)) {
            fail(p->c, &op->loc, "operand has no address");
        }
        u->type = pointer(p->c, t);
    } else if (is(op, "++") || is(op, "--")) {
        modifiable(p, a);
        if (!scalar(t) || (t->kind == TY_PTR && !complete(t->base))) {
            fail(p->c, &op->loc, "invalid update operand");
        }
        u->kind = AST_UPDATE;
        u->postfix = postfix;
        u->type = qualified(p->c, t, 0);
        u->compute = integer(t) ? promote(p->c, t) : u->type;
    } else if (is(op, "*")) {
        a = value(p, a);
        if (a->type->kind != TY_PTR) {
            fail(p->c, &op->loc, "dereference requires pointer");
        }
        u->type = a->type->base;
        u->lvalue = u->type->kind != TY_FUNC && u->type->kind != TY_VOID;
    } else if (is(op, "!")) {
        a = condition_expr(p, a);
        u->type = basic(p, TY_INT);
    } else {
        a = promotion(p, a);
        if (!arithmetic(a->type) || (is(op, "~") && !integer(a->type))) {
            fail(p->c, &op->loc, "invalid unary operand");
        }
        u->type = a->type;
    }
    u->left = a;
    return u;
}
static Type *pointer_common(Parser *p, Ast *a, Ast *b, bool equality) {
    Type *x = a->type, *y = b->type;
    if (equality && x->kind == TY_PTR && zero(p, b)) {
        return x;
    }
    if (equality && y->kind == TY_PTR && zero(p, a)) {
        return y;
    }
    if (!ptr_compatible(p, x, y, equality) || (!equality && x->base->kind == TY_FUNC)) {
        fail(p->c, &a->token->loc, "incompatible pointer operands");
    }
    Type *base = x->base->kind == TY_VOID || y->base->kind == TY_VOID
                     ? basic(p, TY_VOID)
                     : composite(p->c, x->base, y->base);
    return pointer(p->c, qualified(p->c, base, x->base->qual | y->base->qual));
}
Ast *binary(Parser *p, Token *op, Ast *left, Ast *right) {
    Ast *a = value(p, left), *b = value(p, right), *r = node(p, AST_BINARY, op, NULL);
    Type *x = a->type, *y = b->type;
    int level = precedence(op->text);
    bool compare = level == 9 || level == 10;
    if (level == 1) {
        r->type = b->type;
    } else if (level == 4 || level == 5) {
        condition_expr(p, a);
        condition_expr(p, b);
        r->type = basic(p, TY_INT);
    } else if (compare && (x->kind == TY_PTR || y->kind == TY_PTR)) {
        Type *common = pointer_common(p, a, b, level == 9);
        a = convert(p, a, common);
        b = convert(p, b, common);
        r->type = basic(p, TY_INT);
    } else if (level == 12 && (x->kind == TY_PTR || y->kind == TY_PTR)) {
        bool plus = is(op, "+");
        if (x->kind == TY_PTR && integer(y) && complete(x->base)) {
            b = convert(p, promotion(p, b), basic(p, TY_LONG));
            r->type = x;
        } else if (plus && integer(x) && y->kind == TY_PTR && complete(y->base)) {
            a = convert(p, promotion(p, a), basic(p, TY_LONG));
            r->type = y;
        } else if (!plus && ptr_compatible(p, x, y, false) && complete(x->base)) {
            r->type = basic(p, TY_LONG);
        } else {
            fail(p->c, &op->loc, "invalid pointer arithmetic");
        }
    } else {
        bool ints = level == 11 || (level >= 6 && level <= 8) || is(op, "%");
        if (!arithmetic(x) || !arithmetic(y) || (ints && (!integer(x) || !integer(y)))) {
            fail(p->c, &op->loc, "invalid operands to '%s'", op->text);
        }
        a = promotion(p, a);
        b = promotion(p, b);
        if (level == 11) {
            r->type = a->type;
        } else {
            Type *type = usual(p->c, a->type, b->type);
            a = convert(p, a, type);
            b = convert(p, b, type);
            r->type = compare ? basic(p, TY_INT) : type;
        }
    }
    r->op = op->text;
    r->left = a;
    r->right = b;
    return r;
}
Ast *assignment(Parser *p, Token *op, Ast *left, Ast *right) {
    modifiable(p, left);
    Ast *r = node(p, AST_ASSIGN, op, qualified(p->c, left->type, 0));
    r->left = left;
    r->op = op->text;
    if (is(op, "=")) {
        r->right = assign_to(p, left->type, right);
    } else {
        Token *arithmetic_op = NEW(p->c, Token);
        *arithmetic_op = *op;
        arithmetic_op->text = slice(p->c, op->text, strlen(op->text) - 1);
        Ast *calc = binary(p, arithmetic_op, left, right);
        if (calc->type->kind == TY_PTR && left->type->kind != TY_PTR) {
            fail(p->c, &op->loc, "invalid compound assignment");
        }
        if (left->type->kind == TY_PTR && calc->type->kind != TY_PTR) {
            fail(p->c, &op->loc, "invalid pointer compound assignment");
        }
        r->compute = calc->type;
        r->right = calc->right;
    }
    return r;
}
Ast *conditional(Parser *p, Token *op, Ast *a, Ast *b, Ast *d) {
    a = condition_expr(p, a);
    b = value(p, b);
    d = value(p, d);
    Type *x = b->type, *y = d->type, *type;
    if (arithmetic(x) && arithmetic(y)) {
        b = promotion(p, b);
        d = promotion(p, d);
        type = usual(p->c, b->type, d->type);
    } else if (x->kind == TY_PTR || y->kind == TY_PTR) {
        type = pointer_common(p, b, d, true);
    } else if ((record(x) || x->kind == TY_VOID) && compatible(x, y)) {
        type = x;
    } else {
        fail(p->c, &op->loc, "incompatible conditional operands");
    }
    Ast *r = node(p, AST_COND, op, type);
    r->left = a;
    r->right = convert(p, b, type);
    r->third = convert(p, d, type);
    return r;
}
