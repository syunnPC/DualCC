/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

void expect(Parser *p, const char *s) {
    Token *t = current(p);
    if (!take(p, s)) {
        fail(p->c, &t->loc, "expected '%s', found '%s'", s,
             t->kind == TK_END ? "end of file" : t->raw);
    }
}
bool identifier(Token *t) {
    static const char *const words[] = {
        "auto",           "break",        "case",     "char",     "const",      "continue",
        "default",        "do",           "double",   "else",     "enum",       "extern",
        "float",          "for",          "goto",     "if",       "inline",     "int",
        "long",           "register",     "restrict", "return",   "short",      "signed",
        "sizeof",         "static",       "struct",   "switch",   "typedef",    "union",
        "unsigned",       "void",         "volatile", "while",    "_Alignas",   "_Alignof",
        "_Atomic",        "_Bool",        "_Complex", "_Generic", "_Imaginary", "_Noreturn",
        "_Static_assert", "_Thread_local"};
    if (!t || t->kind != TK_ID) {
        return false;
    }
    for (size_t i = 0; i < sizeof words / sizeof *words; i++) {
        if (is(t, words[i])) {
            return false;
        }
    }
    return true;
}
Token *name_token(Parser *p) {
    Token *t = current(p);
    if (!identifier(t)) {
        fail(p->c, &t->loc, "expected identifier");
    }
    p->pos++;
    return t;
}
Ast *node(Parser *p, AstKind kind, Token *t, Type *type) {
    Ast *a = NEW(p->c, Ast);
    *a = (Ast){.kind = kind, .token = t, .type = type};
    return a;
}
Ast *literal(Parser *p, Token *t, Number n) {
    Ast *a = node(p, AST_NUMBER, t, n.type);
    a->bits = n.bits;
    return a;
}
void static_assertion(Parser *p) {
    Token *t = current(p);
    expect(p, "_Static_assert");
    expect(p, "(");
    Ast *a = expression(p, 3);
    expect(p, ",");
    Token *msg = current(p);
    if (msg->kind != TK_STRING) {
        fail(p->c, &msg->loc, "expected assertion message");
    }
    Ast *str = expression(p, 14);
    if (str->kind != AST_STRING) {
        fail(p->c, &msg->loc, "expected string literal");
    }
    expect(p, ")");
    expect(p, ";");
    if (!ice_value(p, a)) {
        fail(p->c, &t->loc, "static assertion failed: %s", msg->raw);
    }
}
Unit *parse(Context *c, const char *path, Vec tokens) {
    Unit *u = NEW(c, Unit);
    u->context = c;
    u->path = path;
    Parser p = {.c = c, .tokens = tokens, .unit = u};
    p.file = enter(&p);
    if (current(&p)->kind == TK_END) {
        fail(c, &current(&p)->loc, "empty translation unit");
    }
    while (current(&p)->kind != TK_END) {
        declaration(&p, NULL);
    }
    for (size_t i = 0; i < u->globals.len; i++) {
        Symbol *s = u->globals.data[i];
        if (s->inline_only && s->inline_violation) {
            fail(c, s->inline_violation,
                 "external inline definition uses internal linkage or modifiable static storage");
        }
        if (s->tentative) {
            if (s->type->kind == TY_ARRAY && !s->type->count) {
                s->type = array_of(c, s->type->base, 1);
            }
            if (!complete(s->type)) {
                fail(c, &s->loc, "incomplete tentative definition of '%s'", s->name);
            }
            s->defined = true;
            s->align = s->align ? s->align : s->type->align;
        }
        if (s->type->kind == TY_FUNC && !s->defined &&
            ((s->used && s->linkage == LINK_INTERNAL) ||
             (s->is_inline && s->linkage == LINK_EXTERNAL))) {
            fail(c, &s->loc, "missing function definition of '%s'", s->name);
        }
    }
    return u;
}
Unit *frontend(Context *c, const PPOptions *options, const char *path) {
    return parse(c, path, preprocess(c, options, path));
}
