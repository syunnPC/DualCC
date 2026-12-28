/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/pp.h"

int precedence(const char *op) {
    static const char *const ops[][6] = {
        {","},        {NULL},     {"?"},          {"||"},       {"&&"},
        {"|"},        {"^"},      {"&"},          {"==", "!="}, {"<", "<=", ">", ">="},
        {"<<", ">>"}, {"+", "-"}, {"*", "/", "%"}};
    for (size_t i = 0; i < sizeof ops / sizeof *ops; i++) {
        for (size_t j = 0; ops[i][j]; j++) {
            if (same(ops[i][j], op)) {
                return (int)i + 1;
            }
        }
    }
    return 0;
}

uint64_t int_binary(Context *c, const Loc *at, const char *op, uint64_t a, uint64_t b,
                    unsigned width, bool unsign) {
    uint64_t sign = UINT64_C(1) << (width - 1), mask = sign * 2 - 1;
    a &= mask;
    bool sa = !unsign && (a & sign);
    if (same(op, "<<") || same(op, ">>")) {
        if (b >= width) {
            fail(c, at, "invalid shift count");
        }
        if (same(op, ">>")) {
            return ((sa ? a | ~mask : a) >> b | (sa && b ? UINT64_MAX << (64 - b) : 0)) & mask;
        }
        if (sa || (!unsign && a > ((sign - 1) >> b))) {
            fail(c, at, "signed left shift overflow");
        }
        return (a << b) & mask;
    }
    b &= mask;
    bool sb = !unsign && (b & sign);
    uint64_t x = sa ? (0 - a) & mask : a, y = sb ? (0 - b) & mask : b;
    bool lt = sa != sb ? sa : a < b;
    if (same(op, "==")) {
        return a == b;
    }
    if (same(op, "!=")) {
        return a != b;
    }
    if (same(op, "<")) {
        return lt;
    }
    if (same(op, ">")) {
        return !lt && a != b;
    }
    if (same(op, "<=")) {
        return lt || a == b;
    }
    if (same(op, ">=")) {
        return !lt;
    }
    if (same(op, "&")) {
        return a & b;
    }
    if (same(op, "|")) {
        return a | b;
    }
    if (same(op, "^")) {
        return a ^ b;
    }
    if (same(op, "&&")) {
        return a && b;
    }
    if (same(op, "||")) {
        return a || b;
    }
    if (same(op, ",")) {
        return b;
    }
    if (same(op, "/") || same(op, "%")) {
        if (!y) {
            fail(c, at, "division by zero in constant expression");
        }
        if (sa && sb && x == sign && y == 1) {
            fail(c, at, "signed division overflow");
        }
        bool rem = same(op, "%");
        uint64_t value = rem ? x % y : x / y;
        return ((rem ? sa : sa != sb) ? 0 - value : value) & mask;
    }
    if (same(op, "*")) {
        if (!unsign && y && x > (sign - (sa == sb)) / y) {
            fail(c, at, "signed multiplication overflow");
        }
        return (a * b) & mask;
    }
    bool plus = same(op, "+");
    uint64_t result = (plus ? a + b : a - b) & mask;
    if (!unsign && ((sa == sb) == plus) && sa != ((result & sign) != 0)) {
        fail(c, at, "signed arithmetic overflow");
    }
    return result;
}

typedef struct {
    uint64_t value;
    bool u;
} Value;
typedef struct {
    Context *c;
    Vec tokens;
    size_t pos;
} Expr;
static Token *peek(Expr *e) {
    return token_at(&e->tokens, e->pos);
}
static Value expression(Expr *e, int min, bool active);
static Value unary(Expr *e, bool active) {
    Token *t = peek(e);
    if (!t) {
        fail(e->c, &token_at(&e->tokens, e->pos - 1)->loc, "missing operand");
    }
    e->pos++;
    if (is(t, "(")) {
        Value v = expression(e, 1, active);
        if (!is(peek(e), ")")) {
            fail(e->c, &t->loc, "missing ')'");
        }
        e->pos++;
        return v;
    }
    if (is(t, "+") || is(t, "-") || is(t, "!") || is(t, "~")) {
        Value a = unary(e, active);
        if (is(t, "!")) {
            return (Value){!a.value, false};
        }
        if (is(t, "~")) {
            a.value = ~a.value;
        }
        if (is(t, "-") && active) {
            a.value = int_binary(e->c, &t->loc, "-", 0, a.value, 64, a.u);
        }
        return a;
    }
    if (t->kind == TK_ID) {
        return (Value){0, false};
    }
    if (t->kind != TK_CHAR && t->kind != TK_NUM) {
        fail(e->c, &t->loc, "expected integer in #if");
    }
    Number n = t->kind == TK_CHAR ? character(e->c, t) : number(e->c, t, true);
    if (t->kind == TK_CHAR && !n.type->unsign && (n.bits >> 31)) {
        n.bits |= UINT64_MAX << 32;
    }
    return (Value){n.bits, n.type->unsign};
}
static Value expression(Expr *e, int min, bool active) {
    Value a = unary(e, active);
    while (peek(e)) {
        Token *op = peek(e);
        int level = precedence(op->text);
        if (level < min) {
            break;
        }
        e->pos++;
        if (level == 3) {
            Value b = expression(e, 1, active && a.value);
            if (!is(peek(e), ":")) {
                fail(e->c, &op->loc, "expected ':'");
            }
            e->pos++;
            Value d = expression(e, 3, active && !a.value);
            a = (Value){a.value ? b.value : d.value, b.u || d.u};
            continue;
        }
        if (level == 1 && active) {
            fail(e->c, &op->loc, "comma in constant expression");
        }
        bool eval = active && !(is(op, "&&") && !a.value) && !(is(op, "||") && a.value);
        Value b = expression(e, level + 1, eval);
        bool u = level == 11 ? a.u : a.u || b.u;
        uint64_t v = active ? int_binary(e->c, &op->loc, op->text, a.value, b.value, 64, u) : 0;
        a = (Value){v, level == 1 ? b.u : (level >= 6 && level <= 8) || level >= 11 ? u : false};
    }
    return a;
}
bool pp_eval(PP *p, Vec tokens) {
    Vec v = {0};
    for (size_t i = 0; i < tokens.len; i++) {
        Token *t = tokens.data[i];
        if (is(t, "defined")) {
            bool paren = is(token_at(&tokens, i + 1), "(");
            if (paren) {
                i++;
            }
            Token *name = token_at(&tokens, ++i);
            if (!name || name->kind != TK_ID || (paren && !is(token_at(&tokens, ++i), ")"))) {
                fail(p->c, &t->loc, "invalid defined operand");
            }
            t = synthetic(p->c, t->loc, TK_NUM, get(&p->macros, name->text) ? "1" : "0");
        }
        push(p->c, &v, t);
    }
    Expr e = {.c = p->c, .tokens = expand(p, v)};
    if (!e.tokens.len) {
        fail(p->c, &token_at(&tokens, 0)->loc, "empty #if expression");
    }
    Value a = expression(&e, 1, true);
    if (peek(&e)) {
        fail(p->c, &peek(&e)->loc, "unexpected token in #if");
    }
    return a.value != 0;
}
