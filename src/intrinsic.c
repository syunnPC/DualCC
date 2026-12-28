/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"
#include "dualcc/ir.h"

static Ast *offset_of(Parser *p, Token *t) {
    Type *type = type_name(p);
    expect(p, ",");
    size_t offset = 0;
    do {
        Token *id = name_token(p);
        Member *m = record(type) && complete(type) ? get(&type->fields, id->text) : NULL;
        if (!m || m->bitfield) {
            fail(p->c, &id->loc, "expected addressable member");
        }
        offset = add_size(p->c, offset, m->offset);
        type = m->type;
        while (take(p, "[")) {
            size_t n = nonnegative(p, expression(p, 1));
            expect(p, "]");
            if (type->kind != TY_ARRAY || (type->count && n >= type->count)) {
                fail(p->c, &id->loc, "invalid member index");
            }
            type = type->base;
            offset = add_size(p->c, offset, mul_size(p->c, n, type->size));
        }
    } while (take(p, "."));
    expect(p, ")");
    return literal(p, t, (Number){basic(p, TY_ULONG), offset});
}
static Ast *operand(Parser *p, bool address, TypeKind to) {
    Ast *x = value(p, expression(p, 2));
    if (address ? x->type->kind != TY_PTR : !integer(x->type)) {
        fail(p->c, &x->token->loc, "invalid intrinsic operand");
    }
    return address ? x : convert(p, x, basic(p, to));
}
Ast *intrinsic(Parser *p, Token *t) {
    const char *s = t->text + 9;
    static const char *const names[] = {"va_start", "va_arg",      "va_copy", "va_end",
                                        "setjmp",   "longjmp",     "fenv",    "syscall",
                                        "offsetof", "unreachable", "halt"};
    bool found = false;
    for (size_t i = 0; i < sizeof names / sizeof *names; i++) {
        found |= same(s, names[i]);
    }
    if (!found) {
        return NULL;
    }
    p->pos++;
    expect(p, "(");
    if (same(s, "offsetof")) {
        return offset_of(p, t);
    }
    Ast *a = node(p, AST_INTRINSIC, t, basic(p, TY_VOID));
    a->op = s;
    if (same(s, "syscall")) {
        Ast *key = expression(p, 2);
        uint64_t n = key->kind == AST_STRING ? UINT64_MAX : ice_value(p, key);
        size_t k = 0;
        for (; k < syscall_count; k++) {
            if (n == syscalls[k].x ||
                (key->kind == AST_STRING && key->bytes.len == strlen(syscalls[k].key) + 1 &&
                 !memcmp(key->bytes.data, syscalls[k].key, key->bytes.len))) {
                break;
            }
        }
        if (k == syscall_count) {
            fail(p->c, &t->loc, "unknown Linux syscall");
        }
        a->bits = k;
        a->type = basic(p, TY_LONG);
        while (take(p, ",")) {
            Ast *x = value(p, expression(p, 2));
            if (!integer(x->type) && x->type->kind != TY_PTR) {
                fail(p->c, &t->loc, "expected pointer or integer syscall operand");
            }
            push(p->c, &a->items, convert(p, x, a->type));
        }
        if (a->items.len != syscalls[k].count && a->items.len != 6) {
            fail(p->c, &t->loc, "incorrect syscall arity");
        }
    } else if (same(s, "fenv")) {
        a->bits = ice_value(p, expression(p, 2));
        if (a->bits > 3) {
            fail(p->c, &t->loc, "invalid floating environment operation");
        }
        expect(p, ",");
        a->left = operand(p, false, TY_INT);
        a->type = basic(p, TY_INT);
    } else if (same(s, "halt")) {
        a->left = operand(p, false, TY_INT);
    } else if (!same(s, "unreachable")) {
        a->left = operand(p, true, TY_VOID);
        if (same(s, "setjmp")) {
            a->type = basic(p, TY_INT);
        } else if (same(s, "longjmp")) {
            expect(p, ",");
            a->right = operand(p, false, TY_INT);
        } else if (same(s, "va_start")) {
            expect(p, ",");
            Ast *last_arg = expression(p, 2);
            if (!p->function || !p->function->type->variadic || last_arg->kind != AST_NAME ||
                last_arg->symbol != last(&p->function->params)) {
                fail(p->c, &t->loc, "va_start requires last named parameter of variadic function");
            }
        } else if (same(s, "va_copy")) {
            expect(p, ",");
            a->right = operand(p, true, TY_VOID);
        } else if (same(s, "va_arg")) {
            expect(p, ",");
            Type *type = type_name(p);
            if (!complete(type) || type->kind == TY_ARRAY || type->kind == TY_FLOAT ||
                (integer(type) && type->size < 4)) {
                fail(p->c, &t->loc, "va_arg requires complete promoted type");
            }
            a->type = qualified(p->c, type, 0);
        }
    }
    expect(p, ")");
    return a;
}
