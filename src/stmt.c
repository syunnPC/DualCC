/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

static Ast *stmt_node(Parser *p, AstKind kind, Token *t) {
    return node(p, kind, t, NULL);
}
static bool label_start(Parser *p) {
    return identifier(current(p)) && is(token_at(&p->tokens, p->pos + 1), ":");
}
Ast *block(Parser *p, bool new_scope) {
    Ast *a = stmt_node(p, AST_BLOCK, current(p));
    expect(p, "{");
    if (new_scope) {
        enter(p);
    }
    while (!take(p, "}")) {
        if (current(p)->kind == TK_END) {
            fail(p->c, &current(p)->loc, "unterminated block");
        }
        if (!label_start(p) && declaration_start(p)) {
            declaration(p, &a->items);
        } else {
            push(p->c, &a->items, statement(p));
        }
    }
    if (new_scope) {
        leave(p);
    }
    return a;
}
static Ast *nested(Parser *p) {
    enter(p);
    Ast *a = statement(p);
    leave(p);
    return a;
}
static Ast *test(Parser *p) {
    expect(p, "(");
    Ast *a = condition_expr(p, expression(p, 1));
    expect(p, ")");
    return a;
}
static Ast *iteration(Parser *p, Token *t, AstKind kind) {
    Ast *a = stmt_node(p, kind, t);
    Ast *loop = p->loop, *brk = p->breakable;
    p->loop = p->breakable = a;
    enter(p);
    if (kind == AST_FOR) {
        expect(p, "(");
        if (declaration_start(p)) {
            a->left = stmt_node(p, AST_BLOCK, current(p));
            p->in_for = true;
            declaration(p, &a->left->items);
            p->in_for = false;
        } else if (!take(p, ";")) {
            a->left = value(p, expression(p, 1));
            expect(p, ";");
        }
        if (!take(p, ";")) {
            a->right = condition_expr(p, expression(p, 1));
            expect(p, ";");
        }
        if (!take(p, ")")) {
            a->third = value(p, expression(p, 1));
            expect(p, ")");
        }
    } else if (kind == AST_WHILE) {
        a->left = test(p);
    }
    a->body = nested(p);
    if (kind == AST_DO) {
        expect(p, "while");
        a->left = test(p);
        expect(p, ";");
    }
    leave(p);
    p->loop = loop;
    p->breakable = brk;
    return a;
}
static Ast *case_label(Parser *p, Token *t) {
    Ast *s = p->selection;
    if (!s) {
        fail(p->c, &t->loc, "case outside switch");
    }
    Ast *a = stmt_node(p, AST_CASE, t);
    a->target = s;
    if (is(t, "case")) {
        Ast *key = expression(p, 3);
        a->left = key;
        a->bits = truncate_bits(widen(ice_value(p, key), key->type), s->left->type);
    }
    for (size_t i = 0; i < s->items.len; i++) {
        Ast *other = s->items.data[i];
        if ((!a->left && !other->left) || (a->left && other->left && a->bits == other->bits)) {
            fail(p->c, &t->loc, "duplicate switch label");
        }
    }
    push(p->c, &s->items, a);
    expect(p, ":");
    a->body = statement(p);
    return a;
}
Ast *statement(Parser *p) {
    Token *t = current(p);
    if (at(p, "{")) {
        return block(p, true);
    }
    if (label_start(p)) {
        p->pos += 2;
        Ast *a = stmt_node(p, AST_LABEL, t);
        a->op = t->text;
        if (get(&p->labels, t->text)) {
            fail(p->c, &t->loc, "duplicate label '%s'", t->text);
        }
        set(p->c, &p->labels, t->text, a);
        a->body = statement(p);
        return a;
    }
    if (take(p, "case") || take(p, "default")) {
        return case_label(p, t);
    }
    if (take(p, "if")) {
        enter(p);
        Ast *a = stmt_node(p, AST_IF, t);
        a->left = test(p);
        a->body = nested(p);
        if (take(p, "else")) {
            a->right = nested(p);
        }
        leave(p);
        return a;
    }
    if (take(p, "switch")) {
        enter(p);
        Ast *s = stmt_node(p, AST_SWITCH, t);
        expect(p, "(");
        s->left = promotion(p, expression(p, 1));
        expect(p, ")");
        if (!integer(s->left->type)) {
            fail(p->c, &t->loc, "switch requires integer");
        }
        Ast *old = p->selection, *brk = p->breakable;
        p->selection = p->breakable = s;
        s->body = nested(p);
        p->selection = old;
        p->breakable = brk;
        leave(p);
        return s;
    }
    if (take(p, "while")) {
        return iteration(p, t, AST_WHILE);
    }
    if (take(p, "do")) {
        return iteration(p, t, AST_DO);
    }
    if (take(p, "for")) {
        return iteration(p, t, AST_FOR);
    }
    if (take(p, "goto")) {
        Ast *a = stmt_node(p, AST_GOTO, t);
        a->op = name_token(p)->text;
        expect(p, ";");
        push(p->c, &p->gotos, a);
        return a;
    }
    if (take(p, "break") || take(p, "continue")) {
        bool brk = is(t, "break");
        Ast *a = stmt_node(p, brk ? AST_BREAK : AST_CONTINUE, t);
        a->target = brk ? p->breakable : p->loop;
        if (!a->target) {
            fail(p->c, &t->loc, "misplaced '%s'", t->text);
        }
        expect(p, ";");
        return a;
    }
    if (take(p, "return")) {
        Ast *a = stmt_node(p, AST_RETURN, t);
        Type *result = p->function->type->base;
        if ((result->kind == TY_VOID) != at(p, ";")) {
            fail(p->c, &t->loc, "return type mismatch");
        }
        if (!at(p, ";")) {
            a->left = assign_to(p, result, expression(p, 1));
        }
        expect(p, ";");
        return a;
    }
    Ast *a = stmt_node(p, AST_EXPR, t);
    if (!at(p, ";")) {
        a->left = value(p, expression(p, 1));
    }
    expect(p, ";");
    return a;
}
