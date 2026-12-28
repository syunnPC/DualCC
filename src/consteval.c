/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

uint64_t truncate_bits(uint64_t bits, Type *t) {
    if (t->kind == TY_BOOL) {
        return bits != 0;
    }
    if (!t->size || t->size >= 8) {
        return bits;
    }
    return bits & ((UINT64_C(1) << (t->size * 8)) - 1);
}
uint64_t widen(uint64_t bits, Type *t) {
    bits = truncate_bits(bits, t);
    if (integer(t) && !t->unsign && t->size < 8 && (bits & (UINT64_C(1) << (8 * t->size - 1)))) {
        bits |= UINT64_MAX << (8 * t->size);
    }
    return bits;
}
static Constant absolute(uint64_t bits) {
    return (Constant){.bits = bits};
}
static bool relocation(Constant a) {
    return a.symbol || a.literal;
}
static bool truth(Constant a, Type *type) {
    if (floating(type)) {
        return (a.bits & ~(UINT64_C(1) << (type->size * 8 - 1))) != 0;
    }
    return relocation(a) || a.bits;
}
static Constant eval(Context *c, Ast *a, bool ice);
static Constant address(Context *c, Ast *a) {
    switch (a->kind) {
        case AST_NAME:
            if (a->symbol->static_duration && !a->symbol->thread_local) {
                return (Constant){.symbol = a->symbol};
            }
            break;
        case AST_STRING:
        case AST_COMPOUND:
            if (a->static_duration) {
                return (Constant){.literal = a};
            }
            break;
        case AST_UNARY:
            if (same(a->op, "*")) {
                return eval(c, a->left, false);
            }
            break;
        case AST_MEMBER: {
            Constant base = address(c, a->left);
            base.bits += a->member->offset;
            return base;
        }
        default:
            break;
    }
    fail(c, &a->token->loc, "expected static address constant");
}
static Constant cast(Context *c, Ast *a, bool ice) {
    Type *src = a->left->type, *dest = a->type;
    const Loc *at = &a->token->loc;
    if (ice && !integer(dest)) {
        fail(c, at, "non-integer cast in integer constant expression");
    }
    bool offset =
        ice && src->kind == TY_PTR && a->left->kind == AST_UNARY && same(a->left->op, "&");
    if (ice && src->kind == TY_PTR && !offset) {
        fail(c, at, "pointer cast in integer constant expression");
    }
    Constant x =
        eval(c, a->left, ice && !offset && !(floating(src) && a->left->kind == AST_NUMBER));
    if (relocation(x)) {
        if (dest->kind != TY_PTR) {
            fail(c, at, "address is not an arithmetic constant");
        }
        return x;
    }
    if (dest->kind == TY_BOOL) {
        return absolute(truth(x, src));
    }
    if (dest->kind == TY_VOID) {
        fail(c, at, "void constant expression");
    }
    if (floating(dest) || floating(src)) {
        return absolute(truncate_bits(fp_convert(c, (Number){src, x.bits}, dest, at), dest));
    }
    return absolute(truncate_bits(widen(x.bits, src), dest));
}
static Constant binary_value(Context *c, Ast *a, bool ice) {
    const Loc *at = &a->token->loc;
    const char *op = a->op;
    Type *x = a->left->type, *y = a->right->type;
    if (same(op, ",")) {
        fail(c, at, "comma in constant expression");
    }
    Constant left = eval(c, a->left, ice);
    if (same(op, "&&") && !truth(left, x)) {
        return absolute(0);
    }
    if (same(op, "||") && truth(left, x)) {
        return absolute(1);
    }
    Constant right = eval(c, a->right, ice);
    if (same(op, "&&") || same(op, "||")) {
        return absolute(truth(right, y));
    }
    if (x->kind == TY_PTR || y->kind == TY_PTR) {
        if (ice || a->type->kind != TY_PTR || (!same(op, "+") && !same(op, "-"))) {
            fail(c, at, "invalid address constant");
        }
        bool first = x->kind == TY_PTR;
        Constant ptr = first ? left : right;
        uint64_t delta = (first ? right.bits : left.bits) * a->type->base->size;
        ptr.bits += same(op, "+") ? delta : 0 - delta;
        return ptr;
    }
    if (floating(x)) {
        return absolute(fp_binary(c, op, (Number){x, left.bits}, (Number){y, right.bits}, at));
    }
    return absolute(
        int_binary(c, at, op, left.bits, right.bits, (unsigned)(8 * x->size), x->unsign));
}
static Constant eval(Context *c, Ast *a, bool ice) {
    const Loc *at = &a->token->loc;
    if (ice && !integer(a->type)) {
        fail(c, at, "expected integer constant expression");
    }
    switch (a->kind) {
        case AST_NUMBER:
            return absolute(a->bits);
        case AST_CAST:
            return cast(c, a, ice);
        case AST_DECAY:
            return address(c, a->left);
        case AST_UNARY: {
            if (same(a->op, "&")) {
                return address(c, a->left);
            }
            Constant x = eval(c, a->left, ice);
            if (same(a->op, "!")) {
                return absolute(!truth(x, a->left->type));
            }
            if (same(a->op, "+")) {
                return x;
            }
            if (same(a->op, "~")) {
                return absolute(truncate_bits(~x.bits, a->type));
            }
            if (same(a->op, "-")) {
                if (floating(a->type)) {
                    return absolute(x.bits ^ (UINT64_C(1) << (8 * a->type->size - 1)));
                }
                return absolute(int_binary(c, at, "-", 0, x.bits, (unsigned)(8 * a->type->size),
                                           a->type->unsign));
            }
            break;
        }
        case AST_BINARY:
            return binary_value(c, a, ice);
        case AST_COND:
            return eval(c, truth(eval(c, a->left, ice), a->left->type) ? a->right : a->third, ice);
        default:
            break;
    }
    fail(c, at,
         ice ? "expected integer constant expression (variable length arrays are unsupported)"
             : "initializer is not constant");
}
Constant evaluate(Context *c, Ast *a, bool ice) {
    return eval(c, a, ice);
}
uint64_t ice_value(Parser *p, Ast *a) {
    return eval(p->c, a, true).bits;
}
size_t nonnegative(Parser *p, Ast *a) {
    uint64_t x = widen(ice_value(p, a), a->type);
    if ((!a->type->unsign && x > INT64_MAX) || x > SIZE_MAX) {
        fail(p->c, &a->token->loc, "expected nonnegative representable constant");
    }
    return (size_t)x;
}
