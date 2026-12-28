/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/pp.h"
#include <time.h>
#include <stdlib.h>
#include <ctype.h>

typedef struct {
    bool active, taken, otherwise, parent;
    Token *start;
} Branch;
typedef struct {
    const char *path;
    size_t revision;
} File;

static bool enabled(Vec *stack) {
    Branch *b = last(stack);
    return !b || b->active;
}
static void arity(Context *c, Token *d, Vec v, size_t n) {
    if (v.len != n) {
        fail(c, &d->loc, "wrong number of operands for #%s", d->text);
    }
}
void pp_pragma(PP *p, Vec v) {
    if (!is(token_at(&v, 0), "STDC")) {
        return;
    }
    Token *key = token_at(&v, 1), *arg = token_at(&v, 2);
    unsigned bit = is(key, "FENV_ACCESS")        ? 1
                   : is(key, "FP_CONTRACT")      ? 2
                   : is(key, "CX_LIMITED_RANGE") ? 4
                                                 : 0;
    if (!bit) {
        return;
    }
    if (v.len != 3 || (!is(arg, "ON") && !is(arg, "OFF") && !is(arg, "DEFAULT"))) {
        fail(p->c, &key->loc, "invalid STDC pragma");
    }
    if (is(arg, "ON")) {
        p->pragmas |= bit;
    } else {
        p->pragmas &= ~bit;
    }
}
static bool condition(PP *p, Token *d, Vec v) {
    if (is(d, "if") || is(d, "elif")) {
        if (!v.len) {
            fail(p->c, &d->loc, "missing conditional expression");
        }
        return pp_eval(p, v);
    }
    arity(p->c, d, v, 1);
    Token *id = v.data[0];
    if (id->kind != TK_ID) {
        fail(p->c, &id->loc, "expected macro name");
    }
    return (get(&p->macros, id->text) != NULL) != is(d, "ifndef");
}
static void flush(PP *p, Vec *pending) {
    if (!pending->len) {
        return;
    }
    Vec v = expand_source(p, *pending);
    extend(p->c, &p->output, &v);
    pending->len = 0;
}
static size_t line_control(PP *p, Token *d, Vec v, const char **name) {
    Context *c = p->c;
    v = expand(p, v);
    Token *t = token_at(&v, 0);
    if (!t || t->kind != TK_NUM || v.len > 2) {
        fail(c, &d->loc, "invalid #line");
    }
    uint64_t n = 0;
    for (const char *q = t->text; *q; q++) {
        if (!isdigit((unsigned char)*q)) {
            fail(c, &t->loc, "expected decimal line number");
        }
        n = n * 10 + (unsigned)(*q - '0');
        if (n > 2147483647) {
            fail(c, &t->loc, "line number out of range");
        }
    }
    if (!n) {
        fail(c, &t->loc, "line number must be positive");
    }
    if (v.len == 2) {
        t = v.data[1];
        if (t->kind != TK_STRING || *t->text != '"') {
            fail(c, &t->loc, "invalid filename in #line");
        }
        Type *type = NULL;
        Bytes b = strings(c, &t, 1, &type);
        *name = (char *)b.data;
    }
    return (size_t)n;
}
void pp_file(PP *p, Source *s) {
    Context *c = p->c;
    const char *key = normalize_path(c, s->path);
    for (size_t i = 0; i < p->files.len; i++) {
        File *f = p->files.data[i];
        if (same(key, f->path) && pp_unchanged(p, f->revision)) {
            fail(c, s->include, "recursive include '%s'", s->path);
        }
    }
    File frame = {key, p->history.len};
    push(c, &p->files, &frame);
    Vec all = lex(c, s), pending = {0}, stack = {0};
    const char *name = s->path;
    size_t base = 1, logical = 1;
    for (size_t i = 0; i < all.len;) {
        Vec line = {0};
        Token *t;
        size_t physical;
        do {
            t = all.data[i++];
            physical = t->loc.line;
            t->loc.line = add_size(c, logical, physical - base);
            t->loc.file = name;
            if (t->kind != TK_NL && t->kind != TK_END) {
                push(c, &line, t);
            }
        } while (t->kind != TK_NL && t->kind != TK_END);
        if (!line.len) {
            continue;
        }
        if (!is(line.data[0], "#")) {
            if (enabled(&stack)) {
                extend(c, &pending, &line);
            }
            continue;
        }
        flush(p, &pending);
        if (line.len == 1) {
            continue;
        }
        Token *d = line.data[1];
        Vec args = {.data = line.data + 2, .len = line.len - 2};
        if (is(d, "if") || is(d, "ifdef") || is(d, "ifndef")) {
            Branch *b = NEW(c, Branch);
            b->parent = enabled(&stack);
            b->start = d;
            b->active = b->parent && condition(p, d, args);
            b->taken = b->active;
            push(c, &stack, b);
        } else if (is(d, "elif") || is(d, "else") || is(d, "endif")) {
            Branch *b = last(&stack);
            if (!b) {
                fail(c, &d->loc, "unmatched #%s", d->text);
            }
            if (!is(d, "elif")) {
                arity(c, d, args, 0);
            }
            if (is(d, "endif")) {
                pop(&stack);
                continue;
            }
            if (b->otherwise) {
                fail(c, &d->loc, "directive after #else");
            }
            b->otherwise = is(d, "else");
            b->active = b->parent && !b->taken && (b->otherwise || condition(p, d, args));
            b->taken |= b->active;
        } else if (enabled(&stack)) {
            if (is(d, "define")) {
                if (!args.len) {
                    fail(c, &d->loc, "missing macro name");
                }
                pp_define(p, args, false);
            } else if (is(d, "undef")) {
                arity(c, d, args, 1);
                pp_undef(p, args.data[0]);
            } else if (is(d, "include")) {
                pp_include(p, s, d, args);
            } else if (is(d, "pragma")) {
                pp_pragma(p, args);
            } else if (is(d, "line")) {
                logical = line_control(p, d, args, &name);
                base = physical + 1;
            } else if (is(d, "error")) {
                Bytes b = {0};
                for (size_t j = 0; j < args.len; j++) {
                    Token *a = args.data[j];
                    if (j && a->space) {
                        put_le(c, &b, ' ', 1);
                    }
                    put_bytes(c, &b, a->raw, strlen(a->raw));
                }
                fail(c, &d->loc, "#error %s", finish(c, &b));
            } else {
                fail(c, &d->loc, "unknown directive '%s'", d->raw);
            }
        }
    }
    if (stack.len) {
        Branch *b = last(&stack);
        fail(c, &b->start->loc, "unterminated conditional");
    }
    flush(p, &pending);
    pop(&p->files);
    if (!p->files.len) {
        push(c, &p->output, last(&all));
    }
}
static void option(PP *p, const char *raw, bool undef, bool builtin) {
    Context *c = p->c;
    const char *eq = strchr(raw, '=');
    const char *body = raw;
    if (!undef && !builtin) {
        body = eq ? format(c, "%s %s", slice(c, raw, (size_t)(eq - raw)), eq + 1)
                  : format(c, "%s 1", raw);
    }
    Vec v = lex(c, source_text(c, "<command-line>", body, NULL));
    pop(&v);
    if (!v.len || (undef && v.len != 1)) {
        fail(c, NULL, "invalid macro option");
    }
    if (undef) {
        pp_undef(p, v.data[0]);
    } else {
        pp_define(p, v, builtin);
    }
}
Vec preprocess(Context *c, const PPOptions *options, const char *path) {
    PPOptions defaults = {0};
    PP p = {.c = c, .options = options ? options : &defaults};
    options = p.options;
    static const char *const names[] = {"__DUALCC__ 1",
                                        "__STDC__ 1",
                                        "__STDC_VERSION__ 201112L",
                                        "__STDC_HOSTED__ 1",
                                        "__STDC_NO_VLA__ 1",
                                        "__STDC_NO_COMPLEX__ 1",
                                        "__STDC_NO_THREADS__ 1",
                                        "__STDC_NO_ATOMICS__ 1",
                                        "__STDC_UTF_16__ 1",
                                        "__STDC_UTF_32__ 1",
                                        "__LINE__",
                                        "__FILE__",
                                        "__TIME__",
                                        "__DATE__"};
    for (size_t i = 0; i < sizeof names / sizeof *names; i++) {
        option(&p, names[i], false, true);
    }
    for (size_t i = 0; i < options->options.len; i++) {
        MacroOption *m = options->options.data[i];
        option(&p, m->text, m->undef, false);
    }
    time_t now = time(NULL);
    const char *epoch = getenv("SOURCE_DATE_EPOCH");
    if (epoch) {
        now = (time_t)strtoll(epoch, NULL, 10);
    }
    struct tm *date = gmtime(&now);
    if (!date) {
        fail(c, NULL, "invalid compilation time");
    }
    p.time = format(c, "\"%02d:%02d:%02d\"", date->tm_hour, date->tm_min, date->tm_sec);
    p.date =
        format(c, "\"%.3s %2d %04d\"", &"JanFebMarAprMayJunJulAugSepOctNovDec"[3 * date->tm_mon],
               date->tm_mday, date->tm_year + 1900);
    Source *s = source_read(c, path, NULL);
    if (!s) {
        io_error(c, path);
    }
    pp_file(&p, s);
    return p.output;
}
void pp_print(Context *c, FILE *out, const Vec *tokens) {
    Token *prev = NULL;
    unsigned flags = 0;
    static const char *const names[] = {"FENV_ACCESS", "FP_CONTRACT", "CX_LIMITED_RANGE"};
    for (size_t i = 0; i < tokens->len; i++) {
        Token *t = tokens->data[i];
        if (t->kind == TK_END) {
            break;
        }
        if (flags != t->pragmas) {
            if (prev) {
                fputc('\n', out);
            }
            for (size_t j = 0; j < sizeof names / sizeof *names; j++) {
                if ((flags ^ t->pragmas) & (1u << j)) {
                    fprintf(out, "#pragma STDC %s %s\n", names[j],
                            t->pragmas & (1u << j) ? "ON" : "OFF");
                }
            }
            prev = NULL;
            flags = t->pragmas;
        }
        if (prev) {
            fputc(t->loc.line != prev->loc.line || t->loc.file != prev->loc.file ? '\n' : ' ', out);
        }
        fputs(t->raw, out);
        prev = t;
    }
    if (prev) {
        fputc('\n', out);
    }
    if (out == stdout && ferror(out)) {
        io_error(c, "preprocessor output");
    }
}
