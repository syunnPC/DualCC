/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/pp.h"

struct Hide {
    const char *name;
    Hide *next;
};
typedef struct {
    Token *name;
    bool function, variadic, builtin;
    Vec params, body;
} Macro;
typedef struct {
    Vec raw, expanded;
    bool ready;
} Arg;

static bool hidden(Hide *h, const char *name) {
    for (; h; h = h->next) {
        if (same(h->name, name)) {
            return true;
        }
    }
    return false;
}
static Hide *hide(Context *c, Hide *h, const char *name) {
    Hide *node = NEW(c, Hide);
    *node = (Hide){name, h};
    return node;
}
static Hide *intersection(Context *c, Hide *a, Hide *b) {
    Hide *h = NULL;
    for (; a; a = a->next) {
        if (hidden(b, a->name)) {
            h = hide(c, h, a->name);
        }
    }
    return h;
}
static size_t parameter(Macro *m, Token *t) {
    for (size_t i = 0; i < m->params.len; i++) {
        if (is(t, m->params.data[i])) {
            return i;
        }
    }
    return SIZE_MAX;
}
static bool matches(Macro *a, Macro *b) {
    if (a->function != b->function || a->variadic != b->variadic ||
        a->params.len != b->params.len || a->body.len != b->body.len) {
        return false;
    }
    for (size_t i = 0; i < a->params.len; i++) {
        if (!same(a->params.data[i], b->params.data[i])) {
            return false;
        }
    }
    for (size_t i = 0; i < a->body.len; i++) {
        Token *l = a->body.data[i], *r = b->body.data[i];
        if (!same(l->raw, r->raw) || (i && l->space != r->space)) {
            return false;
        }
    }
    return true;
}
/* Compare the first previous binding for each changed name with its current one.
   This distinguishes guarded re-inclusion from a cycle that undoes its own changes. */
bool pp_unchanged(PP *p, size_t revision) {
    Map seen = {0};
    for (size_t i = revision; i < p->history.len; i++) {
        Entry *change = p->history.data[i];
        if (get(&seen, change->key)) {
            continue;
        }
        Macro *now = get(&p->macros, change->key);
        if (now != change->value && (!now || !change->value || !matches(now, change->value))) {
            return false;
        }
        set(p->c, &seen, change->key, change);
    }
    return true;
}
static void change_macro(PP *p, const char *key, Macro *macro) {
    Entry *change = NEW(p->c, Entry);
    *change = (Entry){key, get(&p->macros, key)};
    push(p->c, &p->history, change);
    set(p->c, &p->macros, key, macro);
}
static void validate_name(PP *p, Token *t) {
    if (t->kind != TK_ID || is(t, "defined") || is(t, "__VA_ARGS__")) {
        fail(p->c, &t->loc, "invalid macro name");
    }
    Macro *old = get(&p->macros, t->text);
    if (old && old->builtin) {
        fail(p->c, &t->loc, "cannot change predefined macro '%s'", t->text);
    }
}
void pp_undef(PP *p, Token *t) {
    validate_name(p, t);
    if (get(&p->macros, t->text)) {
        change_macro(p, t->text, NULL);
    }
}
void pp_define(PP *p, Vec v, bool builtin) {
    Context *c = p->c;
    Token *name = token_at(&v, 0);
    if (!name) {
        fail(c, NULL, "expected macro name");
    }
    validate_name(p, name);
    Macro *m = NEW(c, Macro);
    m->name = name;
    m->builtin = builtin;
    size_t i = 1;
    Token *t = token_at(&v, i);
    if (t && !t->space && !is(t, "(")) {
        fail(c, &t->loc, "missing whitespace before replacement list");
    }
    if (is(t, "(") && !t->space) {
        m->function = true;
        i++;
        if (!is(token_at(&v, i), ")")) {
            for (;;) {
                t = token_at(&v, i++);
                if (is(t, "...")) {
                    m->variadic = true;
                    push(c, &m->params, "__VA_ARGS__");
                    break;
                }
                if (!t || t->kind != TK_ID || parameter(m, t) != SIZE_MAX || is(t, "__VA_ARGS__")) {
                    fail(c, &name->loc, "invalid or duplicate macro parameter");
                }
                push(c, &m->params, (void *)t->text);
                if (!is(token_at(&v, i), ",")) {
                    break;
                }
                i++;
            }
        }
        if (!is(token_at(&v, i++), ")")) {
            fail(c, &name->loc, "expected ')' in macro definition");
        }
    }
    for (; i < v.len; i++) {
        t = v.data[i];
        if (is(t, "##") && (!m->body.len || i + 1 == v.len)) {
            fail(c, &t->loc, "'##' at edge of replacement list");
        }
        if (is(t, "#") && m->function && parameter(m, token_at(&v, i + 1)) == SIZE_MAX) {
            fail(c, &t->loc, "'#' must precede a parameter");
        }
        if (is(t, "__VA_ARGS__") && !m->variadic) {
            fail(c, &t->loc, "__VA_ARGS__ outside variadic macro");
        }
        push(c, &m->body, t);
    }
    Macro *old = get(&p->macros, name->text);
    if (old && !matches(old, m)) {
        fail(c, &name->loc, "incompatible macro redefinition '%s'", name->text);
    }
    if (!old) {
        change_macro(p, name->text, m);
    }
}
static void append_quoted(Context *c, Bytes *b, const char *s, bool escape) {
    for (; *s; s++) {
        if (escape && (*s == '"' || *s == '\\')) {
            put_le(c, b, '\\', 1);
        }
        put_bytes(c, b, s, 1);
    }
}
const char *quoted(Context *c, const char *s) {
    Bytes b = {0};
    put_le(c, &b, '"', 1);
    append_quoted(c, &b, s, true);
    put_le(c, &b, '"', 1);
    return finish(c, &b);
}
static Token *stringify(Context *c, Loc loc, Vec raw) {
    Bytes b = {0};
    put_le(c, &b, '"', 1);
    for (size_t i = 0; i < raw.len; i++) {
        Token *t = raw.data[i];
        if (i && t->space) {
            put_le(c, &b, ' ', 1);
        }
        append_quoted(c, &b, t->raw, t->kind == TK_CHAR || t->kind == TK_STRING);
    }
    put_le(c, &b, '"', 1);
    return synthetic(c, loc, TK_STRING, finish(c, &b));
}
static Token *clone(Context *c, Token *t) {
    Token *u = NEW(c, Token);
    *u = *t;
    return u;
}

static Token *arguments(Context *c, Macro *m, Token *call, Vec *input, Arg *args) {
    pop(input);
    size_t depth = 0, i = 0;
    for (;;) {
        Token *t = pop(input);
        if (!t) {
            fail(c, &call->loc, "unterminated invocation of '%s'", call->text);
        }
        if (!depth && is(t, ")")) {
            if (m->params.len ? i + 1 != m->params.len : i != 0) {
                fail(c, &call->loc, "wrong number of macro arguments");
            }
            return t;
        }
        if (!depth && is(t, ",") && (!m->variadic || i + 1 < m->params.len)) {
            i++;
            continue;
        }
        if (i >= m->params.len) {
            fail(c, &call->loc, "too many macro arguments");
        }
        if (is(t, "(")) {
            depth++;
        }
        if (is(t, ")")) {
            depth--;
        }
        push(c, &args[i].raw, t);
    }
}
/* Only ## in the replacement list pastes. Argument tokens named ## remain ordinary tokens. */
static Vec substitute(PP *p, Macro *m, Token *call, Arg *args, Hide *mask) {
    Context *c = p->c;
    Vec result = {0};
    bool join = false;
    for (size_t i = 0; i < m->body.len; i++) {
        Token *t = m->body.data[i];
        if (is(t, "##")) {
            join = true;
            continue;
        }
        Vec part = {0};
        size_t k = parameter(m, t);
        if (args && is(t, "#")) {
            k = parameter(m, m->body.data[++i]);
            push(c, &part, stringify(c, t->loc, args[k].raw));
        } else if (args && k != SIZE_MAX) {
            Arg *a = args + k;
            if (join || is(token_at(&m->body, i + 1), "##")) {
                part = a->raw;
                if (!part.len) {
                    push(c, &part, synthetic(c, t->loc, TK_EMPTY, ""));
                }
            } else {
                if (!a->ready) {
                    a->expanded = expand(p, a->raw);
                    a->ready = true;
                }
                part = a->expanded;
            }
        } else {
            push(c, &part, t);
        }
        for (size_t j = 0; j < part.len; j++) {
            Token *item = clone(c, part.data[j]);
            if (!j) {
                item->space = t->space;
            }
            if (join) {
                Token *left = pop(&result);
                if (!left) {
                    fail(c, &call->loc, "missing paste operand");
                }
                if (item->kind == TK_EMPTY) {
                    item = left;
                } else if (left->kind != TK_EMPTY) {
                    Hide *common = intersection(c, left->hide, item->hide);
                    item = paste(c, call->loc, format(c, "%s%s", left->raw, item->raw));
                    item->hide = common;
                    item->space = left->space;
                }
                join = false;
            }
            push(c, &result, item);
        }
    }
    Vec out = {0};
    for (size_t i = 0; i < result.len; i++) {
        Token *t = result.data[i];
        if (t->kind == TK_EMPTY) {
            continue;
        }
        Loc *origin = NEW(c, Loc);
        *origin = t->loc;
        if (!origin->expansion && call->loc.expansion) {
            origin->expansion = call->loc.expansion;
            origin->macro = call->loc.macro;
        }
        t->loc = call->loc;
        t->loc.macro = call->text;
        t->loc.expansion = origin;
        if (!out.len) {
            t->space = call->space;
        }
        Hide *prior = t->hide;
        t->hide = mask;
        for (Hide *h = prior; h; h = h->next) {
            if (!hidden(mask, h->name)) {
                t->hide = hide(c, t->hide, h->name);
            }
        }
        push(c, &out, t);
    }
    return out;
}
static void pragma_op(PP *p, Token *call, Vec *input) {
    Context *c = p->c;
    if (!is(pop(input), "(")) {
        fail(c, &call->loc, "expected '(' after _Pragma");
    }
    Vec arg = {0};
    size_t depth = 0;
    for (;;) {
        Token *t = pop(input);
        if (!t) {
            fail(c, &call->loc, "unterminated _Pragma");
        }
        if (is(t, "(")) {
            depth++;
        }
        if (is(t, ")")) {
            if (!depth) {
                break;
            }
            depth--;
        }
        push(c, &arg, t);
    }
    arg = expand(p, arg);
    Token *s = token_at(&arg, 0);
    if (arg.len != 1 || s->kind != TK_STRING) {
        fail(c, &call->loc, "expected _Pragma string");
    }
    Bytes b = {0};
    for (const char *q = strchr(s->raw, '"') + 1; *q != '"'; q++) {
        if (*q == '\\' && (q[1] == '"' || q[1] == '\\')) {
            q++;
        }
        put_bytes(c, &b, q, 1);
    }
    Vec line = lex(c, source_text(c, call->loc.file, finish(c, &b), NULL));
    pop(&line);
    for (size_t i = 0; i < line.len; i++) {
        token_at(&line, i)->loc = call->loc;
    }
    pp_pragma(p, line);
}
static Vec rescan(PP *p, Vec tokens, bool source) {
    Context *c = p->c;
    Vec input = {0}, out = {0};
    for (size_t i = tokens.len; i--;) {
        push(c, &input, tokens.data[i]);
    }
    while (input.len) {
        Token *t = pop(&input);
        if (is(t, "_Pragma")) {
            pragma_op(p, t, &input);
            continue;
        }
        Macro *m = t->kind == TK_ID ? get(&p->macros, t->text) : NULL;
        if (!m || hidden(t->hide, t->text) || (m->function && !is(last(&input), "("))) {
            if (is(t, "__VA_ARGS__")) {
                fail(c, &t->loc, "__VA_ARGS__ outside replacement list");
            }
            if (source && is(t, "{")) {
                unsigned *flags = NEW(c, unsigned);
                *flags = p->pragmas;
                push(c, &p->pragma_stack, flags);
            }
            if (source && is(t, "}") && p->pragma_stack.len) {
                p->pragmas = *(unsigned *)pop(&p->pragma_stack);
            }
            if (t->pragmas != p->pragmas) {
                t = clone(c, t);
                t->pragmas = p->pragmas;
            }
            push(c, &out, t);
            continue;
        }
        if (m->builtin && !m->body.len) {
            bool line = is(t, "__LINE__");
            const char *raw = line                ? format(c, "%zu", t->loc.line)
                              : is(t, "__FILE__") ? quoted(c, t->loc.file)
                              : is(t, "__DATE__") ? p->date
                                                  : p->time;
            Token *u = synthetic(c, t->loc, line ? TK_NUM : TK_STRING, raw);
            u->space = t->space;
            u->pragmas = p->pragmas;
            push(c, &out, u);
            continue;
        }
        Hide *mask = t->hide;
        Arg *args = NULL;
        if (m->function) {
            args = alloc_array(c, m->params.len, sizeof *args);
            Token *end = arguments(c, m, t, &input, args);
            mask = intersection(c, mask, end->hide);
        }
        Vec r = substitute(p, m, t, args, hide(c, mask, m->name->text));
        for (size_t i = r.len; i--;) {
            push(c, &input, r.data[i]);
        }
    }
    return out;
}
Vec expand(PP *p, Vec tokens) {
    return rescan(p, tokens, false);
}
Vec expand_source(PP *p, Vec tokens) {
    return rescan(p, tokens, true);
}
