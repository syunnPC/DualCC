/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_TOKEN_H
#define DUALCC_TOKEN_H
#include "source.h"
#include "type.h"
typedef enum {
    TK_END,
    TK_NL,
    TK_ID,
    TK_NUM,
    TK_CHAR,
    TK_STRING,
    TK_HEADER,
    TK_PUNCT,
    TK_OTHER,
    TK_EMPTY
} TokenKind;
typedef struct Hide Hide;
typedef struct Token {
    TokenKind kind;
    const char *text, *raw;
    Loc loc;
    bool space;
    Hide *hide;
    unsigned pragmas;
} Token;
typedef struct {
    Type *type;
    uint64_t bits;
} Number;
static inline bool is(const Token *t, const char *s) {
    return t && same(t->text, s);
}
static inline Token *token_at(const Vec *v, size_t i) {
    return i < v->len ? v->data[i] : NULL;
}
Vec lex(Context *c, Source *source);
Token *synthetic(Context *c, Loc loc, TokenKind kind, const char *text);
Token *paste(Context *c, Loc loc, const char *spelling);
Number number(Context *c, Token *t, bool pp);
Number character(Context *c, Token *t);
Bytes strings(Context *c, Token **tokens, size_t count, Type **element);
uint64_t fp_convert(Context *c, Number value, Type *dest, const Loc *at);
uint64_t fp_binary(Context *c, const char *op, Number a, Number b, const Loc *at);
int precedence(const char *op);
uint64_t int_binary(Context *c, const Loc *at, const char *op, uint64_t a, uint64_t b,
                    unsigned width, bool unsign);
#endif
