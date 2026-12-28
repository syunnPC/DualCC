/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_PARSER_H
#define DUALCC_PARSER_H
#include "dualcc/sema.h"
struct Scope {
    Scope *outer;
    Map ids, tags;
};
typedef struct {
    Context *c;
    Unit *unit;
    Vec tokens;
    size_t pos;
    Scope *scope, *file;
    Symbol *function;
    Map labels, linked;
    Vec gotos;
    Ast *loop, *selection, *breakable;
    bool in_for;
} Parser;
typedef struct {
    Type *type;
    Storage storage;
    size_t align;
    bool thread_local, is_inline, noreturn, align_spec, anonymous;
} Spec;
typedef struct {
    Token *name;
    Type *type;
    size_t minimum;
} Decl;

static inline Token *current(Parser *p) {
    return token_at(&p->tokens, p->pos);
}
static inline bool at(Parser *p, const char *s) {
    return is(current(p), s);
}
static inline bool take(Parser *p, const char *s) {
    if (!at(p, s)) {
        return false;
    }
    p->pos++;
    return true;
}
static inline Type *basic(Parser *p, TypeKind k) {
    return primitive(p->c, k);
}
static inline bool file_scope(Parser *p) {
    return p->scope == p->file;
}
void expect(Parser *p, const char *s);
bool identifier(Token *t);
Token *name_token(Parser *p);
bool type_start(Parser *p);
bool declaration_start(Parser *p);
Scope *enter(Parser *p);
void leave(Parser *p);
Symbol *lookup(Parser *p, const char *name);
Type *tag_lookup(Parser *p, const char *name);
Symbol *declare(Parser *p, Spec spec, Decl decl, bool definition);
void bind(Parser *p, Symbol *s);
Spec specifiers(Parser *p);
Decl declarator(Parser *p, Type *base, bool abstract, bool param);
Type *type_name(Parser *p);
Type *aggregate(Parser *p, TypeKind kind, Token *start, bool *anonymous);
void static_assertion(Parser *p);
void declaration(Parser *p, Vec *items);
Ast *statement(Parser *p);
Ast *block(Parser *p, bool new_scope);
Ast *node(Parser *p, AstKind kind, Token *t, Type *type);
Ast *literal(Parser *p, Token *t, Number n);
Ast *intrinsic(Parser *p, Token *t);
Ast *expression(Parser *p, int min);
Ast *convert(Parser *p, Ast *a, Type *type);
Ast *value(Parser *p, Ast *a);
Ast *promotion(Parser *p, Ast *a);
Ast *assign_to(Parser *p, Type *dest, Ast *src);
Ast *binary(Parser *p, Token *op, Ast *left, Ast *right);
Ast *unary_op(Parser *p, Token *op, Ast *a, bool postfix);
Ast *conditional(Parser *p, Token *op, Ast *a, Ast *b, Ast *d);
Ast *assignment(Parser *p, Token *op, Ast *left, Ast *right);
Ast *condition_expr(Parser *p, Ast *a);
bool bit_field(Ast *a);
Init *initializer(Parser *p, Type **type, bool constant);
uint64_t ice_value(Parser *p, Ast *a);
size_t nonnegative(Parser *p, Ast *a);
uint64_t widen(uint64_t bits, Type *t);
uint64_t truncate_bits(uint64_t bits, Type *t);
#endif
