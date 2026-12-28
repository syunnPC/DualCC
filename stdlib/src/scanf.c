/* SPDX-License-Identifier: Apache-2.0 */
#include "format.h"
#include <wctype.h>
typedef struct {
    FILE *file;
    const void *buf;
    size_t n;
    int wide, look, has;
} Reader;
static int look(Reader *r) {
    if (!r->has) {
        if (r->file) {
            r->look = r->wide ? (int)fgetwc(r->file) : fgetc(r->file);
        } else {
            int v =
                r->wide ? ((const wchar_t *)r->buf)[r->n] : ((const unsigned char *)r->buf)[r->n];
            r->look = v ? v : EOF;
        }
        r->has = 1;
    }
    return r->look;
}
static int consume(Reader *r) {
    int v = look(r);
    if (v != EOF) {
        r->has = 0;
        r->n++;
    }
    return v;
}
static int space(int wide, int c) {
    return wide ? iswspace((unsigned)c) : isspace(c);
}
static void skip(Reader *r) {
    while (space(r->wide, look(r))) {
        consume(r);
    }
}
typedef struct {
    Reader *r;
    char *s;
    size_t len, cap;
    int width, bad;
} Token;
static int current(Token *t) {
    return t->width ? look(t->r) : EOF;
}
static int append(Token *t) {
    if (current(t) == EOF) {
        return 0;
    }
    if (t->len + 1 >= t->cap) {
        size_t cap = t->cap ? 2 * t->cap : 64;
        char *p = realloc(t->s, cap);
        if (!p) {
            t->bad = 1;
            t->width = 0;
            return 0;
        }
        t->s = p;
        t->cap = cap;
    }
    t->s[t->len++] = (char)consume(t->r);
    t->s[t->len] = 0;
    t->width--;
    return 1;
}
static int accept(Token *t, int c) {
    return tolower(current(t)) == c && append(t);
}
static int word(Token *t, const char *s) {
    while (*s) {
        if (!accept(t, *s++)) {
            return 0;
        }
    }
    return 1;
}
static void sign(Token *t) {
    if (!accept(t, '+')) {
        accept(t, '-');
    }
}
static int digits(Token *t, int base) {
    int any = 0;
    while (base == 16 ? isxdigit(current(t)) : isdigit(current(t)) && current(t) < '0' + base) {
        if (!append(t)) {
            break;
        }
        any = 1;
    }
    return any;
}
static int numeric(Token *t, int c, int l, va_list ap, int suppress) {
    sign(t);
    int fp = strchr("aAeEfFgG", c) != NULL;
    if (fp && (tolower(current(t)) == 'i' || tolower(current(t)) == 'n')) {
        if (tolower(current(t)) == 'i') {
            if (!word(t, "inf") || (tolower(current(t)) == 'i' && !word(t, "inity"))) {
                return 0;
            }
        } else if (!word(t, "nan")) {
            return 0;
        } else if (accept(t, '(')) {
            while (isalnum(current(t)) || current(t) == '_') {
                if (!append(t)) {
                    return 0;
                }
            }
            if (!accept(t, ')')) {
                return 0;
            }
        }
    } else {
        int base = c == 'o' ? 8 : c == 'x' || c == 'X' || c == 'p' ? 16 : 10;
        int any = accept(t, '0');
        if (any && (fp || c == 'i' || base == 16) && accept(t, 'x')) {
            base = 16;
            any = 0;
        } else if (any && c == 'i') {
            base = 8;
        }
        any |= digits(t, base);
        if (fp && accept(t, '.')) {
            any |= digits(t, base);
        }
        if (!any) {
            return 0;
        }
        if (fp && accept(t, base == 16 ? 'p' : 'e')) {
            sign(t);
            if (!digits(t, 10)) {
                return 0;
            }
        }
        if (!suppress && !t->bad && !fp) {
            if (c == 'p') {
                *va_arg(ap, void **) = (void *)strtoul(t->s, NULL, 16);
            } else {
                int uns = c != 'd' && c != 'i';
                unsigned long v =
                    uns ? strtoul(t->s, NULL, base) : (unsigned long)strtol(t->s, NULL, base);
                store_int(ap, l, uns, v);
            }
        }
    }
    if (t->bad) {
        return 0;
    }
    if (!suppress && fp) {
        if (l == CAP_L) {
            *va_arg(ap, long double *) = strtold(t->s, NULL);
        } else if (l == L) {
            *va_arg(ap, double *) = strtod(t->s, NULL);
        } else {
            *va_arg(ap, float *) = strtof(t->s, NULL);
        }
    }
    return 1;
}
static int inset(Format set, size_t end, int c) {
    int invert = match(&set, '^');
    while (set.i < end) {
        int a = next(&set), b = a;
        if (set.i + 1 < end && match(&set, '-')) {
            b = next(&set);
        }
        if (c >= a && c <= b) {
            return !invert;
        }
    }
    return invert;
}
static int characters(Reader *r, Format *p, int c, int l, int width, va_list ap, int suppress) {
    Format set = *p;
    size_t end = 0;
    if (c == '[') {
        match(p, '^');
        match(p, ']');
        while (peek(p) && peek(p) != ']') {
            next(p);
        }
        end = p->i;
        if (!match(p, ']')) {
            return 0;
        }
    }
    char *bytes = NULL;
    wchar_t *wide = NULL;
    if (!suppress) {
        if (l == L) {
            wide = va_arg(ap, wchar_t *);
        } else {
            bytes = va_arg(ap, char *);
        }
    }
    mbstate_t st = {0};
    int count = 0;
    while (count < width) {
        int v = look(r);
        if (v == EOF || (c == 's' && space(r->wide, v)) || (c == '[' && !inset(set, end, v))) {
            break;
        }
        consume(r);
        if (l == L) {
            if (!r->wide) {
                char b = (char)v;
                size_t n = mbrtowc(&v, &b, 1, &st);
                if (n == (size_t)-2) {
                    continue;
                }
                if (n == (size_t)-1) {
                    return -1;
                }
            }
            if (wide) {
                *wide++ = v;
            }
        } else if (r->wide) {
            char buf[4];
            size_t n = wcrtomb(buf, v, &st);
            if (n > 4) {
                return -1;
            }
            if (bytes) {
                memcpy(bytes, buf, n);
                bytes += n;
            }
        } else if (bytes) {
            *bytes++ = (char)v;
        }
        count++;
    }
    if (!mbsinit(&st)) {
        errno = EILSEQ;
        return -1;
    }
    if (!count) {
        return 0;
    }
    if (c != 'c') {
        if (bytes) {
            *bytes = 0;
        }
        if (wide) {
            *wide = 0;
        }
    }
    return 1;
}
static int scan(FILE *file, const void *buf, int wide, const void *fmt, va_list ap) {
    Reader r = {file, buf, 0, wide, 0, 0};
    Format p = {fmt, 0, wide};
    int assigned = 0, converted = 0, input_error = 0;
    if (file && fwide(file, wide ? 1 : -1) != (wide ? 1 : -1)) {
        return EOF;
    }
    while (peek(&p)) {
        int c = next(&p);
        if (space(wide, c)) {
            skip(&r);
            continue;
        }
        if (c != '%' || match(&p, '%')) {
            if (look(&r) != c) {
                input_error = look(&r) == EOF;
                break;
            }
            consume(&r);
            continue;
        }
        int suppress = match(&p, '*'), width = number(&p), l = length_code(&p);
        c = next(&p);
        if (!c) {
            break;
        }
        if (c == 'n') {
            if (!suppress) {
                store_int(ap, l, 0, r.n);
            }
            converted = 1;
            continue;
        }
        if (!width) {
            width = c == 'c' ? 1 : INT_MAX;
        }
        if (c != 'c' && c != '[') {
            skip(&r);
        }
        if (look(&r) == EOF) {
            input_error = 1;
            break;
        }
        int ok;
        if (c == 'c' || c == 's' || c == '[') {
            ok = characters(&r, &p, c, l, width, ap, suppress);
        } else {
            Token t = {.r = &r, .width = width};
            ok = numeric(&t, c, l, ap, suppress);
            if (t.bad) {
                ok = -1;
            }
            free(t.s);
        }
        if (ok <= 0) {
            input_error = ok < 0;
            break;
        }
        converted = 1;
        assigned += !suppress;
    }
    if (file && r.has && r.look != EOF) {
        if (wide) {
            ungetwc((wint_t)r.look, file);
        } else {
            ungetc(r.look, file);
        }
    }
    return !converted && input_error ? EOF : assigned;
}
int scanf(const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = scan(stdin, NULL, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vscanf(const char *restrict fmt, __dc_va ap) {
    return scan(stdin, NULL, 0, fmt, ap);
}
int fscanf(FILE *restrict stream, const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = scan(stream, NULL, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vfscanf(FILE *restrict stream, const char *restrict fmt, __dc_va ap) {
    return scan(stream, NULL, 0, fmt, ap);
}
int sscanf(const char *restrict buf, const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = scan(NULL, buf, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vsscanf(const char *restrict buf, const char *restrict fmt, __dc_va ap) {
    return scan(NULL, buf, 0, fmt, ap);
}
int wscanf(const wchar_t *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = scan(stdin, NULL, 1, fmt, ap);
    va_end(ap);
    return r;
}
int vwscanf(const wchar_t *restrict fmt, __dc_va ap) {
    return scan(stdin, NULL, 1, fmt, ap);
}
int fwscanf(struct __dc_file *restrict stream, const wchar_t *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = scan(stream, NULL, 1, fmt, ap);
    va_end(ap);
    return r;
}
int vfwscanf(struct __dc_file *restrict stream, const wchar_t *restrict fmt, __dc_va ap) {
    return scan(stream, NULL, 1, fmt, ap);
}
int swscanf(const wchar_t *restrict buf, const wchar_t *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = scan(NULL, buf, 1, fmt, ap);
    va_end(ap);
    return r;
}
int vswscanf(const wchar_t *restrict buf, const wchar_t *restrict fmt, __dc_va ap) {
    return scan(NULL, buf, 1, fmt, ap);
}
