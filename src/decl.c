/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"

static unsigned qualifier(Token *t) {
    return is(t, "const")      ? Q_CONST
           : is(t, "volatile") ? Q_VOLATILE
           : is(t, "restrict") ? Q_RESTRICT
                               : 0;
}
static unsigned qualifiers(Parser *p) {
    unsigned q = 0;
    while (qualifier(current(p))) {
        q |= qualifier(current(p));
        p->pos++;
    }
    return q;
}
static Storage storage(Token *t) {
    if (is(t, "typedef")) {
        return SC_TYPEDEF;
    }
    if (is(t, "extern")) {
        return SC_EXTERN;
    }
    if (is(t, "static")) {
        return SC_STATIC;
    }
    if (is(t, "register")) {
        return SC_REGISTER;
    }
    if (is(t, "auto")) {
        return SC_AUTO;
    }
    return SC_NONE;
}
static bool alias(Parser *p, Token *t) {
    Symbol *s = identifier(t) ? lookup(p, t->text) : NULL;
    return s && s->storage == SC_TYPEDEF;
}
static bool starts_type(Parser *p, Token *t) {
    static const char *const words[] = {
        "void",   "_Bool",    "char",   "short", "int",  "long",    "float",    "double",
        "signed", "unsigned", "struct", "union", "enum", "_Atomic", "_Complex", "_Imaginary"};
    if (!t || t->kind != TK_ID) {
        return false;
    }
    if (qualifier(t) || alias(p, t)) {
        return true;
    }
    for (size_t i = 0; i < sizeof words / sizeof *words; i++) {
        if (is(t, words[i])) {
            return true;
        }
    }
    return false;
}
bool type_start(Parser *p) {
    return starts_type(p, current(p));
}
bool declaration_start(Parser *p) {
    return type_start(p) || storage(current(p)) || at(p, "_Alignas") || at(p, "inline") ||
           at(p, "_Noreturn") || at(p, "_Thread_local") || at(p, "_Static_assert");
}
static void alignment(Parser *p, Spec *s, Token *t) {
    expect(p, "(");
    size_t n;
    if (type_start(p)) {
        Type *type = type_name(p);
        if (!complete(type)) {
            fail(p->c, &t->loc, "alignment of incomplete type");
        }
        n = type->align;
    } else {
        n = nonnegative(p, expression(p, 3));
    }
    expect(p, ")");
    if (n > ELF_SEGMENT_ALIGNMENT || (n && (n & (n - 1)))) {
        fail(p->c, &t->loc, "unsupported alignment");
    }
    if (n > s->align) {
        s->align = n;
    }
    s->align_spec = true;
}

Spec specifiers(Parser *p) {
    Spec s = {0};
    Token *start = current(p);
    unsigned q = 0, longs = 0;
    bool small = false, sign = false, unsign = false;
    TypeKind k = TY_INT;
    bool explicit_type = false;
    for (;;) {
        Token *t = current(p);
        Storage sc = storage(t);
        if (sc) {
            if (s.storage) {
                fail(p->c, &t->loc, "multiple storage classes");
            }
            s.storage = sc;
            p->pos++;
        } else if (take(p, "_Thread_local")) {
            if (s.thread_local) {
                fail(p->c, &t->loc, "duplicate _Thread_local");
            }
            s.thread_local = true;
        } else if (take(p, "inline")) {
            s.is_inline = true;
        } else if (take(p, "_Noreturn")) {
            s.noreturn = true;
        } else if (take(p, "_Alignas")) {
            alignment(p, &s, t);
        } else if (qualifier(t)) {
            q |= qualifiers(p);
        } else if (at(p, "_Complex") || at(p, "_Imaginary") || at(p, "_Atomic")) {
            fail(p->c, &t->loc, "unsupported type '%s'", t->text);
        } else if (take(p, "long")) {
            if (++longs > 2) {
                fail(p->c, &t->loc, "too many long specifiers");
            }
        } else if (take(p, "short")) {
            if (small) {
                fail(p->c, &t->loc, "duplicate short");
            }
            small = true;
        } else if (take(p, "signed") || take(p, "unsigned")) {
            if (sign || unsign) {
                fail(p->c, &t->loc, "conflicting signedness");
            }
            sign = is(t, "signed");
            unsign = !sign;
        } else if (type_start(p)) {
            if (alias(p, t) && (explicit_type || longs || small || sign || unsign)) {
                break;
            }
            if (explicit_type) {
                fail(p->c, &t->loc, "multiple type specifiers");
            }
            explicit_type = true;
            p->pos++;
            if (is(t, "struct") || is(t, "union") || is(t, "enum")) {
                TypeKind kind = is(t, "struct") ? TY_STRUCT : is(t, "union") ? TY_UNION : TY_ENUM;
                s.type = aggregate(p, kind, t, &s.anonymous);
            } else if (alias(p, t)) {
                s.type = lookup(p, t->text)->type;
            } else {
                k = is(t, "void")     ? TY_VOID
                    : is(t, "_Bool")  ? TY_BOOL
                    : is(t, "char")   ? TY_CHAR
                    : is(t, "double") ? TY_DOUBLE
                    : is(t, "float")  ? TY_FLOAT
                                      : TY_INT;
            }
        } else {
            break;
        }
    }
    if (!explicit_type && !sign && !unsign && !small && !longs) {
        fail(p->c, &start->loc, "expected type specifier");
    }
    if (s.thread_local && s.storage && s.storage != SC_EXTERN && s.storage != SC_STATIC) {
        fail(p->c, &start->loc, "invalid thread storage class");
    }
    if ((small && longs) || (s.type && (small || longs || sign || unsign)) ||
        ((sign || unsign) && k != TY_INT && k != TY_CHAR) || (small && k != TY_INT) ||
        (longs && k != TY_INT && !(longs == 1 && k == TY_DOUBLE))) {
        fail(p->c, &start->loc, "invalid combination of type specifiers");
    }
    if (!s.type) {
        if (k == TY_CHAR && (sign || unsign)) {
            k = unsign ? TY_UCHAR : TY_SCHAR;
        } else if (k == TY_INT) {
            k = small ? TY_SHORT : longs == 2 ? TY_LLONG : longs ? TY_LONG : TY_INT;
            if (unsign) {
                k = (TypeKind)(k + 1);
            }
        } else if (longs) {
            k = TY_LDOUBLE;
        }
        s.type = basic(p, k);
    }
    if ((q & Q_RESTRICT) && (s.type->kind != TY_PTR || s.type->base->kind == TY_FUNC)) {
        fail(p->c, &start->loc, "restrict requires a pointer to object");
    }
    s.type = qualified(p->c, s.type, s.type->qual | q);
    return s;
}
typedef struct {
    Type *part;
    Token *token;
    bool minimum;
} Modifier;
static void parameters(Parser *p, Type *f) {
    f->scope = enter(p);
    if (take(p, ")")) {
        leave(p);
        return;
    }
    if (at(p, "void") && is(token_at(&p->tokens, p->pos + 1), ")")) {
        p->pos += 2;
        f->prototype = true;
        leave(p);
        return;
    }
    f->prototype = declaration_start(p);
    f->old_style = !f->prototype;
    do {
        Symbol *s = NEW(p->c, Symbol);
        Token *id;
        if (f->prototype) {
            if (take(p, "...")) {
                if (!f->params.len) {
                    fail(p->c, &current(p)->loc, "ellipsis needs a fixed parameter");
                }
                f->variadic = true;
                break;
            }
            Token *start = current(p);
            Spec spec = specifiers(p);
            if ((spec.storage && spec.storage != SC_REGISTER) || spec.is_inline || spec.noreturn ||
                spec.thread_local || spec.align_spec) {
                fail(p->c, &start->loc, "invalid parameter specifier");
            }
            Decl d = declarator(p, spec.type, true, true);
            id = d.name;
            s->type = d.type;
            s->storage = spec.storage;
            s->minimum = d.minimum;
            if (s->type->kind == TY_VOID) {
                if (!id && !f->params.len && !spec.storage && take(p, ")")) {
                    leave(p);
                    return;
                }
                fail(p->c, &start->loc, "invalid void parameter");
            }
        } else {
            id = name_token(p);
            s->type = basic(p, TY_INT);
        }
        if (id) {
            s->loc = id->loc;
            s->name = id->text;
            bind(p, s);
        }
        s->align = s->type->align;
        push(p->c, &f->params, s);
    } while (take(p, ","));
    expect(p, ")");
    leave(p);
}
static Modifier *modifier(Parser *p, TypeKind k, Token *t) {
    Modifier *m = NEW(p->c, Modifier);
    m->token = t;
    m->part = NEW(p->c, Type);
    m->part->kind = k;
    return m;
}
/* Collect modifiers outward from the identifier, then apply them in reverse. */
static void modifiers(Parser *p, Vec *mods, Token **id, bool abstract) {
    Vec stars = {0};
    while (at(p, "*")) {
        Modifier *m = modifier(p, TY_PTR, current(p));
        p->pos++;
        if (at(p, "_Atomic")) {
            fail(p->c, &current(p)->loc, "_Atomic is unsupported");
        }
        m->part->qual = qualifiers(p);
        push(p->c, &stars, m);
    }
    Token *next = token_at(&p->tokens, p->pos + 1);
    if (at(p, "(") &&
        (!abstract || (!starts_type(p, next) && !is(next, ")") && !is(next, "register")))) {
        p->pos++;
        modifiers(p, mods, id, abstract);
        expect(p, ")");
    } else if (identifier(current(p))) {
        *id = name_token(p);
    } else if (!abstract) {
        fail(p->c, &current(p)->loc, "expected declarator name");
    }
    while (at(p, "[") || at(p, "(")) {
        Token *t = current(p);
        p->pos++;
        if (is(t, "[")) {
            Modifier *m = modifier(p, TY_ARRAY, t);
            m->minimum = take(p, "static");
            m->part->qual = qualifiers(p);
            if (!m->minimum) {
                m->minimum = take(p, "static");
            }
            if (at(p, "*") && is(token_at(&p->tokens, p->pos + 1), "]")) {
                fail(p->c, &t->loc, "variable length arrays are unsupported");
            }
            if (!at(p, "]")) {
                Ast *a = expression(p, 2);
                m->part->count = nonnegative(p, a);
                if (!m->part->count) {
                    fail(p->c, &t->loc, "array bound must be positive");
                }
            } else if (m->minimum) {
                fail(p->c, &t->loc, "static requires array bound");
            }
            expect(p, "]");
            push(p->c, mods, m);
        } else {
            Modifier *m = modifier(p, TY_FUNC, t);
            parameters(p, m->part);
            push(p->c, mods, m);
        }
    }
    while (stars.len) {
        push(p->c, mods, pop(&stars));
    }
}
Decl declarator(Parser *p, Type *base, bool abstract, bool param) {
    Vec mods = {0};
    Decl d = {0};
    modifiers(p, &mods, &d.name, abstract);
    while (mods.len) {
        Modifier *m = pop(&mods);
        Type *part = m->part;
        Token *t = m->token;
        if (part->kind == TY_PTR) {
            if ((part->qual & Q_RESTRICT) && base->kind == TY_FUNC) {
                fail(p->c, &t->loc, "restrict on function pointer");
            }
            base = qualified(p->c, pointer(p->c, base), part->qual);
        } else if (part->kind == TY_ARRAY) {
            if (!complete(base) || base->flexible) {
                fail(p->c, &t->loc, "invalid array element type");
            }
            if ((part->qual || m->minimum) && (!param || mods.len)) {
                fail(p->c, &t->loc, "array qualifiers require outermost parameter array");
            }
            if (param && !mods.len) {
                if (m->minimum) {
                    d.minimum = part->count;
                }
                base = qualified(p->c, pointer(p->c, base), part->qual);
            } else {
                base = array_of(p->c, base, part->count);
            }
        } else {
            if (base->kind == TY_FUNC || base->kind == TY_ARRAY) {
                fail(p->c, &t->loc, "invalid function return type");
            }
            if (part->old_style && (mods.len || param)) {
                fail(p->c, &t->loc, "identifier list outside function definition");
            }
            part->base = base;
            base = part;
        }
    }
    if (param && (base->kind == TY_FUNC || base->kind == TY_ARRAY)) {
        base = pointer(p->c, base->kind == TY_FUNC ? base : base->base);
    }
    d.type = base;
    return d;
}
Type *type_name(Parser *p) {
    Token *start = current(p);
    Spec s = specifiers(p);
    if (s.storage || s.thread_local || s.is_inline || s.noreturn || s.align_spec) {
        fail(p->c, &start->loc, "invalid type name");
    }
    Decl d = declarator(p, s.type, true, false);
    if (d.name || d.type->old_style) {
        fail(p->c, &start->loc, "identifier in type name");
    }
    return d.type;
}
static void old_parameters(Parser *p, Type *f) {
    Scope *saved = p->scope;
    p->scope = f->scope;
    while (!at(p, "{")) {
        Token *t = current(p);
        Spec s = specifiers(p);
        if ((s.storage && s.storage != SC_REGISTER) || s.align_spec || s.thread_local ||
            s.is_inline || s.noreturn) {
            fail(p->c, &t->loc, "invalid parameter declaration");
        }
        do {
            Decl d = declarator(p, s.type, false, true);
            Symbol *param = get(&p->scope->ids, d.name->text);
            if (!param || param->defined || d.type->kind == TY_VOID) {
                fail(p->c, &d.name->loc, "invalid old-style parameter");
            }
            param->type = d.type;
            param->storage = s.storage;
            param->align = d.type->align;
            param->defined = true;
        } while (take(p, ","));
        expect(p, ";");
    }
    for (size_t i = 0; i < f->params.len; i++) {
        Symbol *param = f->params.data[i];
        if (!param->defined) {
            fail(p->c, &param->loc, "missing old-style parameter declaration");
        }
    }
    p->scope = saved;
}
static void function(Parser *p, Spec s, Decl d) {
    Context *c = p->c;
    Type *f = d.type;
    if (s.storage == SC_TYPEDEF || s.type == f || !f->scope || f->scope->outer != p->file) {
        fail(c, &d.name->loc, "invalid function definition");
    }
    if (f->old_style) {
        old_parameters(p, f);
    }
    if (f->base->kind != TY_VOID && !complete(f->base)) {
        fail(c, &d.name->loc, "incomplete return type");
    }
    if (!f->prototype) {
        f->old_style = true;
    }
    Symbol *sym = declare(p, s, d, true);
    p->function = sym;
    p->scope = f->scope;
    p->labels = (Map){0};
    p->gotos = (Vec){0};
    sym->params = f->params;
    for (size_t i = 0; i < f->params.len; i++) {
        Symbol *param = f->params.data[i];
        if (!param->name || !complete(param->type)) {
            fail(c, &d.name->loc, "definition requires named complete parameters");
        }
    }
    Symbol *name = NEW(c, Symbol);
    size_t length = add_size(c, strlen(sym->name), 1);
    *name = (Symbol){.name = "__func__",
                     .loc = d.name->loc,
                     .storage = SC_STATIC,
                     .static_duration = true,
                     .defined = true,
                     .align = 1,
                     .type = array_of(c, qualified(c, basic(p, TY_CHAR), Q_CONST), length)};
    Ast *str = node(p, AST_STRING, d.name, name->type);
    str->lvalue = true;
    str->static_duration = true;
    put_bytes(c, &str->bytes, sym->name, length);
    name->init = NEW(c, Init);
    name->init->type = name->type;
    name->init->value = str;
    bind(p, name);
    push(c, &sym->locals, name);
    sym->body = block(p, false);
    for (size_t i = 0; i < p->gotos.len; i++) {
        Ast *a = p->gotos.data[i];
        a->target = get(&p->labels, a->op);
        if (!a->target) {
            fail(c, &a->token->loc, "unknown label '%s'", a->op);
        }
    }
    p->scope = p->file;
    p->function = NULL;
}
void declaration(Parser *p, Vec *items) {
    if (at(p, "_Static_assert")) {
        static_assertion(p);
        return;
    }
    Token *t = current(p);
    Spec s = specifiers(p);
    if (take(p, ";")) {
        if ((!record(s.type) && s.type->kind != TY_ENUM) || (record(s.type) && s.anonymous) ||
            s.storage || s.thread_local || s.is_inline || s.noreturn || s.align_spec) {
            fail(p->c, &t->loc, "declaration declares nothing");
        }
        return;
    }
    bool first = true;
    do {
        Decl d = declarator(p, s.type, false, false);
        bool func = d.type->kind == TY_FUNC;
        if (func && file_scope(p) && first &&
            (at(p, "{") || (d.type->old_style && declaration_start(p)))) {
            function(p, s, d);
            return;
        }
        if (func && d.type->old_style) {
            fail(p->c, &d.name->loc, "identifier list outside definition");
        }
        bool init = take(p, "=");
        if (init &&
            (func || s.storage == SC_TYPEDEF || (!file_scope(p) && s.storage == SC_EXTERN))) {
            fail(p->c, &d.name->loc, "invalid initializer");
        }
        Symbol *sym = declare(p, s, d, init);
        if (init) {
            sym->init = initializer(p, &sym->type, sym->static_duration);
        }
        if (!func && s.storage != SC_TYPEDEF && !complete(sym->type) &&
            (init || (!file_scope(p) && s.storage != SC_EXTERN) ||
             (file_scope(p) && s.storage == SC_STATIC))) {
            fail(p->c, &d.name->loc, "incomplete object type");
        }
        if (items && s.storage != SC_TYPEDEF && s.storage != SC_EXTERN && !func) {
            Ast *a = node(p, AST_DECL, d.name, sym->type);
            a->symbol = sym;
            a->init = sym->init;
            push(p->c, items, a);
        }
        first = false;
    } while (take(p, ","));
    expect(p, ";");
}
