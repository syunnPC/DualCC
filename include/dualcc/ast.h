/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_AST_H
#define DUALCC_AST_H
#include "token.h"
typedef enum {
    AST_NUMBER,
    AST_NAME,
    AST_STRING,
    AST_COMPOUND,
    AST_LOAD,
    AST_DECAY,
    AST_CAST,
    AST_UNARY,
    AST_UPDATE,
    AST_BINARY,
    AST_ASSIGN,
    AST_COND,
    AST_MEMBER,
    AST_CALL,
    AST_INTRINSIC,
    AST_BLOCK,
    AST_DECL,
    AST_EXPR,
    AST_IF,
    AST_SWITCH,
    AST_CASE,
    AST_WHILE,
    AST_DO,
    AST_FOR,
    AST_GOTO,
    AST_LABEL,
    AST_BREAK,
    AST_CONTINUE,
    AST_RETURN
} AstKind;
typedef enum { SC_NONE, SC_TYPEDEF, SC_EXTERN, SC_STATIC, SC_AUTO, SC_REGISTER, SC_ENUM } Storage;
typedef enum { LINK_NONE, LINK_INTERNAL, LINK_EXTERNAL } Linkage;
typedef struct Ast Ast;
typedef struct Init Init;
typedef struct Unit Unit;
typedef struct {
    Symbol *symbol;
    Ast *literal;
    uint64_t bits;
} Constant;
struct Init {
    Type *type;
    size_t offset, index, child_limit;
    Member *member;
    Ast *value;
    Constant constant;
    Vec children;
};
struct Symbol {
    const char *name;
    Loc loc;
    Type *type;
    Storage storage;
    Linkage linkage;
    bool defined, tentative, thread_local, static_duration, is_inline, inline_only, noreturn, used;
    size_t align, minimum;
    uint64_t enum_value;
    Init *init;
    Ast *body;
    Vec locals, params;
    const Loc *inline_violation;
    Type *external_type;
    void *binding;
    size_t object;
};
struct Ast {
    AstKind kind;
    Token *token;
    Type *type, *compute;
    const char *op;
    Ast *left, *right, *third, *body, *target;
    Vec items;
    Symbol *symbol;
    Member *member;
    Init *init;
    Bytes bytes;
    uint64_t bits;
    bool lvalue, postfix, static_duration;
    void *binding;
    size_t label, next;
};
struct Unit {
    Context *context;
    const char *path;
    Vec globals, records, literals;
};
#endif
