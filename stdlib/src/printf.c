/* SPDX-License-Identifier: Apache-2.0 */
#include "format.h"
#include "fp.h"
typedef struct {
    FILE *file;
    void *buf;
    size_t cap, n;
    int wide, bad;
} Writer;
static void put(Writer *w, int c) {
    if (w->bad) {
        return;
    }
    if (w->file) {
        if (w->wide ? fputwc(c, w->file) == WEOF : fputc(c, w->file) == EOF) {
            w->bad = 1;
            return;
        }
    } else if (w->cap && w->n < w->cap - 1) {
        if (w->wide) {
            ((wchar_t *)w->buf)[w->n] = c;
        } else {
            ((char *)w->buf)[w->n] = (char)c;
        }
    }
    w->n++;
}
static void repeat(Writer *w, int c, long n) {
    if (n <= 0) {
        return;
    }
    while (n && !w->bad && (w->file || w->n < w->cap)) {
        put(w, c);
        n--;
    }
    w->n += n;
}
static void ascii(Writer *w, const char *s, int n) {
    for (int i = 0; i < n; i++) {
        put(w, (unsigned char)s[i]);
    }
}
static long text(Writer *w, const void *s, int src_wide, int one, int prec, int emit) {
    long len = 0;
    mbstate_t st = {0};
    size_t i = 0;
    while (prec < 0 || len < prec) {
        int c = src_wide ? ((const wchar_t *)s)[i] : ((const unsigned char *)s)[i];
        if (!one && !c) {
            break;
        }
        if (src_wide && !w->wide) {
            char b[4];
            size_t n = wcrtomb(b, c, &st);
            if (n > 4) {
                w->bad = 1;
                break;
            }
            if (prec >= 0 && len + (long)n > prec) {
                break;
            }
            if (emit) {
                ascii(w, b, (int)n);
            }
            len += n;
            i++;
        } else {
            if (!src_wide && w->wide) {
                size_t k = mbrtowc(&c, (const char *)s + i, one ? 1 : 4, &st);
                if (k > 4) {
                    errno = EILSEQ;
                    w->bad = 1;
                    break;
                }
                i += k;
            } else {
                i++;
            }
            if (emit) {
                put(w, c);
            }
            len++;
        }
        if (one) {
            break;
        }
    }
    return len;
}
static unsigned long integer(va_list ap, int l, int uns) {
    if (uns) {
        if (l == LL) {
            return va_arg(ap, unsigned long long);
        }
        if (l >= L) {
            return va_arg(ap, unsigned long);
        }
        if (l == HH) {
            return (unsigned char)va_arg(ap, int);
        }
        if (l == H) {
            return (unsigned short)va_arg(ap, int);
        }
        return va_arg(ap, unsigned);
    }
    if (l == LL) {
        return (unsigned long)va_arg(ap, long long);
    }
    if (l >= L) {
        return (unsigned long)va_arg(ap, long);
    }
    int x = va_arg(ap, int);
    return l == HH ? (signed char)x : l == H ? (short)x : x;
}
static int print(FILE *file, void *buf, size_t cap, int wide, const void *fmt, va_list ap) {
    Writer w = {file, buf, cap, 0, wide, 0};
    Format p = {fmt, 0, wide};
    if (file && fwide(file, wide ? 1 : -1) != (wide ? 1 : -1)) {
        return -1;
    }
    while (peek(&p) && !w.bad) {
        int c = next(&p);
        if (c != '%' || match(&p, '%')) {
            put(&w, c);
            continue;
        }
        int left = 0, zero = 0, alt = 0, plus = 0, space = 0;
        for (;;) {
            if (match(&p, '-')) {
                left = 1;
            } else if (match(&p, '+')) {
                plus = 1;
            } else if (match(&p, ' ')) {
                space = 1;
            } else if (match(&p, '#')) {
                alt = 1;
            } else if (match(&p, '0')) {
                zero = 1;
            } else {
                break;
            }
        }
        long width = match(&p, '*') ? va_arg(ap, int) : number(&p);
        if (width < 0) {
            width = -width;
            left = 1;
        }
        int prec = -1;
        if (match(&p, '.')) {
            prec = match(&p, '*') ? va_arg(ap, int) : number(&p);
        }
        int l = length_code(&p);
        c = next(&p);
        if (c == 'n') {
            store_int(ap, l, 0, w.n);
            continue;
        }
        if (c == 's' || c == 'c') {
            int wc = 0;
            char b = 0;
            const void *s;
            if (c == 'c') {
                if (l == L) {
                    wc = (int)va_arg(ap, wint_t);
                    s = &wc;
                } else {
                    b = (char)va_arg(ap, int);
                    s = &b;
                }
                prec = -1;
            } else if (l == L) {
                s = va_arg(ap, const wchar_t *);
            } else {
                s = va_arg(ap, const char *);
            }
            long n = text(&w, s, l == L, c == 'c', prec, 0);
            if (!left) {
                repeat(&w, ' ', width - n);
            }
            text(&w, s, l == L, c == 'c', prec, 1);
            if (left) {
                repeat(&w, ' ', width - n);
            }
            continue;
        }
        char content[1600], prefix[3];
        int np = 0, n = 0, pad = 0, extra = 0;
        char *start = content;
        int sign = plus ? '+' : space ? ' ' : 0;
        if (c && strchr("aAeEfFgG", c)) {
            double x = l == CAP_L ? (double)va_arg(ap, long double) : va_arg(ap, double);
            int neg = signbit(x);
            if (neg) {
                sign = '-';
            }
            if (sign) {
                prefix[np++] = (char)sign;
            }
            if (!isfinite(x)) {
                zero = 0;
                n = 3;
                strcpy(content,
                       isnan(x) ? (isupper(c) ? "NAN" : "nan") : (isupper(c) ? "INF" : "inf"));
            } else {
                if (tolower(c) == 'a') {
                    prefix[np++] = '0';
                    prefix[np++] = c == 'a' ? 'x' : 'X';
                }
                n = __dc_decimal(content, x, c, prec, alt, neg, &extra);
            }
        } else if (c && strchr("diouxXp", c)) {
            int uns = c != 'd' && c != 'i';
            unsigned long v = c == 'p' ? (unsigned long)va_arg(ap, void *) : integer(ap, l, uns);
            if (!uns) {
                if ((long)v < 0) {
                    sign = '-';
                    v = 0UL - v;
                }
                if (sign) {
                    prefix[np++] = (char)sign;
                }
            }
            unsigned base = c == 'o' ? 8 : c == 'p' || tolower(c) == 'x' ? 16 : 10;
            if (c == 'p' || (alt && v && base == 16)) {
                prefix[np++] = '0';
                prefix[np++] = c == 'X' ? 'X' : 'x';
            }
            const char *alphabet = c == 'X' ? "0123456789ABCDEF" : "0123456789abcdef";
            start = content + sizeof content;
            if (v || prec != 0 || c == 'p') {
                do {
                    *--start = alphabet[v % base];
                    n++;
                    v /= base;
                } while (v);
            }
            if (prec >= 0) {
                zero = 0;
                if (prec > n) {
                    pad = prec - n;
                }
            }
            if (alt && base == 8 && !pad && (!n || *start != '0')) {
                pad = 1;
            }
        } else {
            w.bad = 1;
            break;
        }
        long gap = width - np - n - pad - extra;
        if (!left && !zero) {
            repeat(&w, ' ', gap);
        }
        ascii(&w, prefix, np);
        if (zero && !left) {
            repeat(&w, '0', gap);
        }
        repeat(&w, '0', pad);
        int end = n;
        if (extra) {
            for (int j = 0; j < n; j++) {
                if (strchr("pP", start[j]) || (tolower(c) != 'a' && strchr("eE", start[j]))) {
                    end = j;
                    break;
                }
            }
        }
        ascii(&w, start, end);
        repeat(&w, '0', extra);
        ascii(&w, start + end, n - end);
        if (left) {
            repeat(&w, ' ', gap);
        }
    }
    if (!file && cap) {
        size_t i = w.n < cap ? w.n : cap - 1;
        if (wide) {
            ((wchar_t *)buf)[i] = 0;
        } else {
            ((char *)buf)[i] = 0;
        }
    }
    if (w.n > INT_MAX) {
        errno = DC_OVERFLOW;
        return -1;
    }
    return w.bad || (wide && !file && w.n >= cap) ? -1 : (int)w.n;
}
int printf(const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(stdout, NULL, SIZE_MAX, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vprintf(const char *restrict fmt, __dc_va ap) {
    return print(stdout, NULL, SIZE_MAX, 0, fmt, ap);
}
int fprintf(FILE *restrict stream, const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(stream, NULL, SIZE_MAX, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vfprintf(FILE *restrict stream, const char *restrict fmt, __dc_va ap) {
    return print(stream, NULL, SIZE_MAX, 0, fmt, ap);
}
int sprintf(char *restrict buf, const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(NULL, buf, SIZE_MAX, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vsprintf(char *restrict buf, const char *restrict fmt, __dc_va ap) {
    return print(NULL, buf, SIZE_MAX, 0, fmt, ap);
}
int snprintf(char *restrict buf, size_t cap, const char *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(NULL, buf, cap, 0, fmt, ap);
    va_end(ap);
    return r;
}
int vsnprintf(char *restrict buf, size_t cap, const char *restrict fmt, __dc_va ap) {
    return print(NULL, buf, cap, 0, fmt, ap);
}
int wprintf(const wchar_t *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(stdout, NULL, SIZE_MAX, 1, fmt, ap);
    va_end(ap);
    return r;
}
int vwprintf(const wchar_t *restrict fmt, __dc_va ap) {
    return print(stdout, NULL, SIZE_MAX, 1, fmt, ap);
}
int fwprintf(struct __dc_file *restrict stream, const wchar_t *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(stream, NULL, SIZE_MAX, 1, fmt, ap);
    va_end(ap);
    return r;
}
int vfwprintf(struct __dc_file *restrict stream, const wchar_t *restrict fmt, __dc_va ap) {
    return print(stream, NULL, SIZE_MAX, 1, fmt, ap);
}
int swprintf(wchar_t *restrict buf, size_t cap, const wchar_t *restrict fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = print(NULL, buf, cap, 1, fmt, ap);
    va_end(ap);
    return r;
}
int vswprintf(wchar_t *restrict buf, size_t cap, const wchar_t *restrict fmt, __dc_va ap) {
    return print(NULL, buf, cap, 1, fmt, ap);
}
