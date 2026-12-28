/* SPDX-License-Identifier: Apache-2.0 */
#include "parser.h"
Scope *enter(Parser *p) {
    Scope *s = NEW(p->c, Scope);
    s->outer = p->scope;
    p->scope = s;
    return s;
}
void leave(Parser *p) {
    p->scope = p->scope->outer;
}
Symbol *lookup(Parser *p, const char *name) {
    for (Scope *s = p->scope; s; s = s->outer) {
        Symbol *sym = get(&s->ids, name);
        if (sym) {
            return sym;
        }
    }
    return NULL;
}
Type *tag_lookup(Parser *p, const char *name) {
    for (Scope *s = p->scope; s; s = s->outer) {
        Type *t = get(&s->tags, name);
        if (t) {
            return t;
        }
    }
    return NULL;
}
void bind(Parser *p, Symbol *s) {
    if (get(&p->scope->ids, s->name)) {
        fail(p->c, &s->loc, "duplicate declaration of '%s'", s->name);
    }
    set(p->c, &p->scope->ids, s->name, s);
}

Symbol *declare(Parser *p, Spec spec, Decl decl, bool definition) {
    Context *c = p->c;
    Token *id = decl.name;
    Type *t = decl.type;
    Storage sc = spec.storage;
    bool file = file_scope(p), func = t->kind == TY_FUNC, alias = sc == SC_TYPEDEF;
    if (spec.is_inline && same(id->text, "main")) {
        fail(c, &id->loc, "main cannot be inline");
    }
    if (file && (sc == SC_AUTO || sc == SC_REGISTER)) {
        fail(c, &id->loc, "invalid file storage class");
    }
    if ((spec.is_inline || spec.noreturn) && (!func || alias)) {
        fail(c, &id->loc, "function specifier on non-function");
    }
    if (func && !alias && sc != SC_NONE && sc != SC_EXTERN && !(file && sc == SC_STATIC)) {
        fail(c, &id->loc, "invalid function storage class");
    }
    if (spec.thread_local && (func || alias || (!file && sc != SC_STATIC && sc != SC_EXTERN))) {
        fail(c, &id->loc, "invalid thread storage class");
    }
    if (spec.align_spec &&
        (func || alias || sc == SC_REGISTER || (spec.align && spec.align < t->align))) {
        fail(c, &id->loc, "invalid alignment");
    }
    if (!alias && t->kind == TY_VOID) {
        fail(c, &id->loc, "object has void type");
    }
    if (p->in_for && (alias || func || sc == SC_EXTERN || sc == SC_STATIC || spec.thread_local)) {
        fail(c, &id->loc, "invalid for-loop declaration");
    }
    Symbol *here = get(&p->scope->ids, id->text), *visible = lookup(p, id->text);
    Linkage link = LINK_NONE;
    if (!alias && (file || func || sc == SC_EXTERN)) {
        link = sc == SC_STATIC ? LINK_INTERNAL : LINK_EXTERNAL;
        if ((sc == SC_EXTERN || (func && sc == SC_NONE)) && visible && visible->linkage) {
            link = visible->linkage;
        }
    }
    Symbol *s = link ? get(&p->linked, id->text) : here;
    if (here && here != s) {
        fail(c, &id->loc, "conflicting declaration of '%s'", id->text);
    }
    if (s) {
        if ((!link && (!alias || s->storage != SC_TYPEDEF)) || s->linkage != link ||
            s->thread_local != spec.thread_local || !compatible(s->type, t)) {
            fail(c, &id->loc, "incompatible redeclaration of '%s'", id->text);
        }
        if (definition && s->defined) {
            fail(c, &id->loc, "multiple definitions of '%s'", id->text);
        }
        if (spec.align && s->align && s->align != spec.align && s->align != t->align) {
            fail(c, &id->loc, "inconsistent alignment");
        }
        s->type = composite(c, s->type, t);
        if (!here) {
            set(c, &p->scope->ids, id->text, s);
        }
    } else {
        s = NEW(c, Symbol);
        *s = (Symbol){.name = id->text,
                      .loc = id->loc,
                      .type = t,
                      .storage = sc,
                      .linkage = link,
                      .thread_local = spec.thread_local,
                      .static_duration = file || link || sc == SC_STATIC,
                      .inline_only = link == LINK_EXTERNAL && func};
        bind(p, s);
        if (link) {
            set(c, &p->linked, s->name, s);
            push(c, &p->unit->globals, s);
        } else if (!alias && p->function) {
            push(c, &p->function->locals, s);
        }
    }
    if (!func && file && !alias && sc != SC_EXTERN && !definition && !s->defined) {
        s->tentative = true;
    }
    if (definition || (!link && !alias)) {
        s->defined = true;
        s->tentative = false;
        s->loc = id->loc;
        s->storage = sc;
    }
    if (p->function && sc == SC_STATIC && !(t->qual & Q_CONST) && !t->has_const) {
        p->function->inline_violation = &id->loc;
    }
    if (file && (!spec.is_inline || sc == SC_EXTERN)) {
        s->inline_only = false;
    }
    s->is_inline |= spec.is_inline;
    s->noreturn |= spec.noreturn;
    if (spec.align > s->align) {
        s->align = spec.align;
    }
    if (t->align > s->align) {
        s->align = t->align;
    }
    return s;
}
void check_units(Context *c, const Vec *units) {
    Map symbols = {0}, definitions = {0};
    for (size_t i = 0; i < units->len; i++) {
        Unit *u = units->data[i];
        for (size_t j = 0; j < u->globals.len; j++) {
            Symbol *s = u->globals.data[j];
            if (s->linkage != LINK_EXTERNAL) {
                continue;
            }
            Symbol *old = get(&symbols, s->name);
            if (old) {
                if (!compatible_external(old->external_type, s->type) ||
                    s->thread_local != old->thread_local) {
                    fail(c, &s->loc, "conflicting external types for '%s'", s->name);
                }
                old->external_type = composite(c, old->external_type, s->type);
            } else {
                s->external_type = s->type;
                set(c, &symbols, s->name, s);
            }
            if (s->defined && !s->inline_only && !s->tentative) {
                if (get(&definitions, s->name)) {
                    fail(c, &s->loc, "multiple external definitions of '%s'", s->name);
                }
                set(c, &definitions, s->name, s);
            }
        }
    }
    for (size_t i = 0; i < units->len; i++) {
        Unit *u = units->data[i];
        for (size_t j = 0; j < u->globals.len; j++) {
            Symbol *s = u->globals.data[j];
            if (s->linkage == LINK_EXTERNAL) {
                Symbol *first = get(&symbols, s->name);
                s->external_type = first->external_type;
            }
        }
    }
}
