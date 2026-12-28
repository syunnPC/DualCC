/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_TYPE_H
#define DUALCC_TYPE_H
#include "base.h"
typedef enum {
    TY_VOID,
    TY_BOOL,
    TY_CHAR,
    TY_SCHAR,
    TY_UCHAR,
    TY_SHORT,
    TY_USHORT,
    TY_INT,
    TY_UINT,
    TY_LONG,
    TY_ULONG,
    TY_LLONG,
    TY_ULLONG,
    TY_FLOAT,
    TY_DOUBLE,
    TY_LDOUBLE,
    TY_ENUM,
    TY_PTR,
    TY_ARRAY,
    TY_FUNC,
    TY_STRUCT,
    TY_UNION
} TypeKind;
enum { Q_CONST = 1, Q_VOLATILE = 2, Q_RESTRICT = 4 };
typedef struct Type Type;
typedef struct Scope Scope;
typedef struct Symbol Symbol;
typedef struct Member {
    const char *name;
    Loc loc;
    Type *type;
    size_t offset, align;
    bool bitfield;
    unsigned bit, width;
} Member;
struct Type {
    TypeKind kind;
    unsigned qual;
    size_t size, align, count;
    bool incomplete, unsign, prototype, variadic, old_style, flexible, has_const;
    Type *base, *origin;
    const char *tag;
    Vec members, params;
    Map fields;
    Scope *scope;
};
Type *primitive(Context *c, TypeKind k);
Type *pointer(Context *c, Type *base);
Type *array_of(Context *c, Type *base, size_t count);
Type *qualified(Context *c, Type *base, unsigned q);
Type *canonical(Type *t);
bool integer(Type *t);
bool floating(Type *t);
bool arithmetic(Type *t);
bool scalar(Type *t);
bool record(Type *t);
bool complete(Type *t);
bool compatible(Type *a, Type *b);
bool compatible_external(Type *a, Type *b);
Type *composite(Context *c, Type *a, Type *b);
Type *promote(Context *c, Type *t);
Type *usual(Context *c, Type *a, Type *b);
#endif
