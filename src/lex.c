/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/token.h"
#include <ctype.h>

Token *synthetic(Context *c, Loc loc, TokenKind kind, const char *text) {
    Token *t = NEW(c, Token);
    *t = (Token){.loc = loc, .kind = kind, .text = text, .raw = text};
    return t;
}
static bool ucn(const char *p) {
    return *p == '\\' && (p[1] == 'u' || p[1] == 'U');
}

static bool identifier(Context *c, const Loc *at, const char **cursor, bool first) {
    const char *p = *cursor;
    uint32_t cp = ucn(p) ? ucn_read(c, at, &p) : utf_read(c, at, &p);
    if (!ident_char(cp, first)) {
        return false;
    }
    *cursor = p;
    return true;
}

static Token *scan(Context *c, const char **cursor, Loc at, bool header) {
    const char *start = *cursor, *p = start;
    TokenKind kind = TK_OTHER;
    const char *name = NULL;
    if (header && (*p == '<' || *p == '"')) {
        char end = *p++ == '<' ? '>' : '"';
        while (*p && *p != '\n' && *p != end) {
            p++;
        }
        if (*p != end || p == start + 1) {
            fail(c, &at, "invalid header name");
        }
        p++;
        kind = TK_HEADER;
    } else {
        if ((*p == 'L' || *p == 'u' || *p == 'U') && (p[1] == '"' || p[1] == '\'')) {
            p++;
        } else if (strncmp(p, "u8\"", 3) == 0) {
            p += 2;
        }
        if (*p == '"' || *p == '\'') {
            char quote = *p++;
            kind = quote == '"' ? TK_STRING : TK_CHAR;
            while (*p && *p != '\n' && *p != quote) {
                if (*p == '\\' && p[1] && p[1] != '\n') {
                    p++;
                }
                p++;
            }
            if (*p != quote) {
                fail(c, &at, "unterminated literal");
            }
            p++;
        } else if (isdigit((unsigned char)*p) || (*p == '.' && isdigit((unsigned char)p[1]))) {
            kind = TK_NUM;
            p++;
            while (*p) {
                if (*p == '.' || ((*p == '+' || *p == '-') && strchr("EePp", p[-1]))) {
                    p++;
                } else if (!identifier(c, &at, &p, false)) {
                    break;
                }
            }
        } else if (identifier(c, &at, &p, true)) {
            kind = TK_ID;
            while (*p && identifier(c, &at, &p, false)) {
            }
            if (memchr(start, '\\', (size_t)(p - start))) {
                Bytes b = {0};
                for (const char *q = start; q < p;) {
                    if (ucn(q)) {
                        utf_write(c, &b, ucn_read(c, &at, &q));
                    } else {
                        put_bytes(c, &b, q++, 1);
                    }
                }
                name = finish(c, &b);
            }
        } else {
            static const char *const multi[] = {"%:%:", ">>=", "<<=", "...", "->", "++", "--", "<<",
                                                ">>",   "<=",  ">=",  "==",  "!=", "&&", "||", "*=",
                                                "/=",   "%=",  "+=",  "-=",  "&=", "^=", "|=", "##",
                                                "<:",   ":>",  "<%",  "%>",  "%:"};
            for (size_t i = 0; i < sizeof multi / sizeof *multi; i++) {
                size_t n = strlen(multi[i]);
                if (strncmp(p, multi[i], n) == 0) {
                    p += n;
                    kind = TK_PUNCT;
                    break;
                }
            }
            if (p == start) {
                if (strchr("[](){}.&*+-~!/%<>^|?:;=,#", *p)) {
                    kind = TK_PUNCT;
                }
                utf_read(c, &at, &p);
            }
        }
    }
    *cursor = p;
    const char *raw = slice(c, start, (size_t)(p - start));
    Token *t = synthetic(c, at, kind, raw);
    if (name) {
        t->text = name;
    }
    if (kind == TK_PUNCT) {
        static const char *const digraphs[][2] = {{"<:", "["}, {":>", "]"}, {"<%", "{"},
                                                  {"%>", "}"}, {"%:", "#"}, {"%:%:", "##"}};
        for (size_t i = 0; i < sizeof digraphs / sizeof *digraphs; i++) {
            if (same(raw, digraphs[i][0])) {
                t->text = digraphs[i][1];
            }
        }
    }
    return t;
}
Token *paste(Context *c, Loc loc, const char *spelling) {
    const char *p = spelling;
    Token *t = scan(c, &p, loc, false);
    if (*p || t->kind == TK_OTHER) {
        fail(c, &loc, "invalid token paste '%s'", spelling);
    }
    return t;
}
Vec lex(Context *c, Source *s) {
    Vec v = {0};
    const char *p = s->text;
    bool space = false, comment = false;
    Loc opening = {0};
    size_t line = 0;
    while (*p) {
        if (*p == '\n' && !comment) {
            push(c, &v, synthetic(c, source_loc(s, p), TK_NL, "\n"));
            p++;
            line = v.len;
            space = true;
        } else if (comment) {
            if (*p == '*' && p[1] == '/') {
                p += 2;
                comment = false;
            } else {
                p++;
            }
        } else if (*p == '/' && p[1] == '*') {
            opening = source_loc(s, p);
            p += 2;
            space = true;
            comment = true;
        } else if (*p == '/' && p[1] == '/') {
            while (*p && *p != '\n') {
                p++;
            }
        } else if (isspace((unsigned char)*p)) {
            space = true;
            p++;
        } else {
            bool header =
                v.len - line == 2 && is(token_at(&v, line), "#") && is(last(&v), "include");
            Loc at = source_loc(s, p);
            Token *t = scan(c, &p, at, header);
            t->space = space;
            space = false;
            push(c, &v, t);
        }
    }
    if (comment) {
        fail(c, &opening, "unterminated comment");
    }
    push(c, &v, synthetic(c, source_loc(s, p), TK_END, ""));
    return v;
}
