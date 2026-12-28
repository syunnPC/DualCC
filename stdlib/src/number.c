/* SPDX-License-Identifier: Apache-2.0 */
#include "fp.h"
#include "../../runtime/significand.h"
#include <inttypes.h>
#include <ctype.h>
#include <wctype.h>
typedef struct {
    const char *s;
    const wchar_t *w;
    size_t i;
} Text;
static int ch(Text *p) {
    return p->w ? p->w[p->i] : (unsigned char)p->s[p->i];
}
static int take(Text *p, int c) {
    if (ch(p) != c) {
        return 0;
    }
    p->i++;
    return 1;
}
static int word(Text *p, const char *s) {
    size_t start = p->i;
    while (*s) {
        if (tolower(ch(p)) != *s++) {
            p->i = start;
            return 0;
        }
        p->i++;
    }
    return 1;
}
static int value(int c) {
    return isdigit(c) ? c - '0' : isalpha(c) ? tolower(c) - 'a' + 10 : 99;
}
static int prefix(Text *p) {
    while (p->w ? iswspace(ch(p)) : isspace(ch(p))) {
        p->i++;
    }
    if (take(p, '-')) {
        return 1;
    }
    take(p, '+');
    return 0;
}
static unsigned long integer(Text *p, int base, int uns) {
    int neg = prefix(p);
    unsigned long limit = uns ? ULONG_MAX : (unsigned long)LONG_MAX + neg;
    if ((base == 16 || !base) && word(p, "0x")) {
        if (value(ch(p)) < 16) {
            base = 16;
        } else {
            p->i -= 2;
        }
    }
    if (!base) {
        base = ch(p) == '0' ? 8 : 10;
    }
    if (base < 2 || base > 36 || value(ch(p)) >= base) {
        p->i = 0;
        return 0;
    }
    unsigned long v = 0;
    int overflow = 0;
    while (value(ch(p)) < base) {
        unsigned d = value(ch(p));
        p->i++;
        if (v > (limit - d) / (unsigned)base) {
            overflow = 1;
        } else {
            v = v * (unsigned)base + d;
        }
    }
    if (overflow) {
        errno = ERANGE;
        v = limit;
        if (uns) {
            return v;
        }
    }
    return neg ? 0UL - v : v;
}
static unsigned long floating(Text *p, int f) {
    int neg = prefix(p);
    unsigned long sign = neg ? (f == 23 ? 1UL << 31 : SIGN) : 0;
    if (word(p, "inf")) {
        word(p, "inity");
        return sign | (f == 23 ? 0x7f800000UL : INF_BITS);
    }
    if (word(p, "nan")) {
        size_t start = p->i;
        unsigned long payload = 0;
        if (take(p, '(')) {
            Text tag = *p;
            while (isalnum(ch(p)) || ch(p) == '_') {
                p->i++;
            }
            if (!take(p, ')')) {
                p->i = start;
            } else {
                int saved = errno;
                payload = integer(&tag, 0, 1);
                errno = saved;
                if (tag.i + 1 != p->i) {
                    payload = 0;
                }
            }
        }
        return sign | (f == 23 ? 0x7fc00000UL : QUIET_BITS) | (payload & ((1UL << (f - 1)) - 1));
    }
    int hex = word(p, "0x"), base = hex ? 16 : 10;
    Significand s = {0};
    int any = 0, point = 0;
    long e = 0;
    for (;;) {
        int d = value(ch(p));
        if (d < base) {
            p->i++;
            any = 1;
            append_digit(&s, d, hex, point);
        } else if (!point && take(p, '.')) {
            point = 1;
        } else {
            break;
        }
    }
    if (!any) {
        if (hex) {
            p->i -= 1 + point;
            return sign;
        }
        p->i = 0;
        return 0;
    }
    size_t start = p->i;
    if (word(p, hex ? "p" : "e")) {
        int minus = take(p, '-');
        if (!minus) {
            take(p, '+');
        }
        if (!isdigit(ch(p))) {
            p->i = start;
        } else {
            long exp = 0;
            while (isdigit(ch(p))) {
                if (exp < LONG_MAX / 100) {
                    exp = exp * 10 + ch(p) - '0';
                }
                p->i++;
            }
            e += minus ? -exp : exp;
        }
    }
    int scale = finish_digits(&s, hex, e);
    return __dc_binary(s.digits, s.count, base, scale, neg, f);
}
long strtol(const char *restrict src, char **restrict end, int base) {
    Text p = {.s = src};
    long result = (long)integer(&p, base, 0);
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
unsigned long strtoul(const char *restrict src, char **restrict end, int base) {
    Text p = {.s = src};
    unsigned long result = (unsigned long)integer(&p, base, 1);
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
long long strtoll(const char *restrict src, char **restrict end, int base) {
    Text p = {.s = src};
    long long result = (long long)integer(&p, base, 0);
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
unsigned long long strtoull(const char *restrict src, char **restrict end, int base) {
    Text p = {.s = src};
    unsigned long long result = (unsigned long long)integer(&p, base, 1);
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
intmax_t strtoimax(const char *restrict src, char **restrict end, int base) {
    Text p = {.s = src};
    intmax_t result = (intmax_t)integer(&p, base, 0);
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
uintmax_t strtoumax(const char *restrict src, char **restrict end, int base) {
    Text p = {.s = src};
    uintmax_t result = (uintmax_t)integer(&p, base, 1);
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
double strtod(const char *restrict src, char **restrict end) {
    Text p = {.s = src};
    double result = real(floating(&p, 52));
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
float strtof(const char *restrict src, char **restrict end) {
    Text p = {.s = src};
    float result = single((unsigned)floating(&p, 23));
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
long double strtold(const char *restrict src, char **restrict end) {
    Text p = {.s = src};
    long double result = real(floating(&p, 52));
    if (end) {
        *end = (char *)src + p.i;
    }
    return result;
}
long wcstol(const wchar_t *restrict src, wchar_t **restrict end, int base) {
    Text p = {.w = src};
    long result = (long)integer(&p, base, 0);
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
unsigned long wcstoul(const wchar_t *restrict src, wchar_t **restrict end, int base) {
    Text p = {.w = src};
    unsigned long result = (unsigned long)integer(&p, base, 1);
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
long long wcstoll(const wchar_t *restrict src, wchar_t **restrict end, int base) {
    Text p = {.w = src};
    long long result = (long long)integer(&p, base, 0);
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
unsigned long long wcstoull(const wchar_t *restrict src, wchar_t **restrict end, int base) {
    Text p = {.w = src};
    unsigned long long result = (unsigned long long)integer(&p, base, 1);
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
intmax_t wcstoimax(const wchar_t *restrict src, wchar_t **restrict end, int base) {
    Text p = {.w = src};
    intmax_t result = (intmax_t)integer(&p, base, 0);
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
uintmax_t wcstoumax(const wchar_t *restrict src, wchar_t **restrict end, int base) {
    Text p = {.w = src};
    uintmax_t result = (uintmax_t)integer(&p, base, 1);
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
double wcstod(const wchar_t *restrict src, wchar_t **restrict end) {
    Text p = {.w = src};
    double result = real(floating(&p, 52));
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
float wcstof(const wchar_t *restrict src, wchar_t **restrict end) {
    Text p = {.w = src};
    float result = single((unsigned)floating(&p, 23));
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
long double wcstold(const wchar_t *restrict src, wchar_t **restrict end) {
    Text p = {.w = src};
    long double result = real(floating(&p, 52));
    if (end) {
        *end = (wchar_t *)src + p.i;
    }
    return result;
}
int atoi(const char *s) {
    return (int)strtol(s, NULL, 10);
}
long atol(const char *s) {
    return strtol(s, NULL, 10);
}
long long atoll(const char *s) {
    return strtoll(s, NULL, 10);
}
double atof(const char *s) {
    return strtod(s, NULL);
}
