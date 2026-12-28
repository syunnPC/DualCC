/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/pp.h"

static Source *try_dir(Context *c, const char *dir, const char *name, const Loc *from) {
    return source_read(c, *dir ? format(c, "%s/%s", dir, name) : name, from);
}
void pp_include(PP *p, Source *source, Token *directive, Vec args) {
    Context *c = p->c;
    const Loc *at = &directive->loc;
    if (!args.len) {
        fail(c, at, "expected header name");
    }
    if (token_at(&args, 0)->kind != TK_HEADER) {
        args = expand(p, args);
    }
    Token *first = token_at(&args, 0);
    const char *name = NULL;
    bool local = false;
    if (args.len == 1 && (first->kind == TK_HEADER || first->kind == TK_STRING) &&
        (*first->raw == '"' || *first->raw == '<')) {
        local = *first->raw == '"';
        name = slice(c, first->raw + 1, strlen(first->raw) - 2);
    } else if (is(first, "<") && is(last(&args), ">")) {
        Bytes b = {0};
        for (size_t i = 1; i + 1 < args.len; i++) {
            Token *t = args.data[i];
            if (is(t, ">")) {
                fail(c, at, "unexpected tokens after header");
            }
            if (i > 1 && t->space) {
                put_le(c, &b, ' ', 1);
            }
            put_bytes(c, &b, t->raw, strlen(t->raw));
        }
        name = finish(c, &b);
    }
    if (!name || !*name) {
        fail(c, at, "invalid #include operand");
    }
    const char *root = p->options->sysroot ? p->options->sysroot : ".";
    Source *s = NULL;
    if (*name == '/') {
        s = source_read(c, name, at);
    } else {
        if (local) {
            const char *slash = strrchr(source->path, '/');
            s = source_read(
                c,
                slash ? format(c, "%s%s",
                               slice(c, source->path, (size_t)(slash - source->path + 1)), name)
                      : name,
                at);
        }
        for (size_t i = 0; !s && i < p->options->dirs.len; i++) {
            s = try_dir(c, p->options->dirs.data[i], name, at);
        }
        if (!s) {
            s = try_dir(c, format(c, "%s/stdlib/include", root), name, at);
        }
        if (!s && p->options->sysroot && !p->options->bundled_only) {
            s = try_dir(c, format(c, "%s/include", root), name, at);
        }
    }
    if (!s) {
        fail(c, at, "header '%s' not found", name);
    }
    pp_file(p, s);
}
