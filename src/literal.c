/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/token.h"
#include <ctype.h>
#include <limits.h>
#include <stdlib.h>

#define DC_CONSTANT_FOLD
#include "../runtime/ratio.h"
#include "../runtime/significand.h"

static unsigned fraction(Type *t) {
    return t->kind == TY_FLOAT ? 23 : 52;
}
static uint64_t signbit_of(Type *t) {
    return UINT64_C(1) << (8 * t->size - 1);
}

static Number real(Context *c, Token *t, bool hex) {
    const char *p = t->text + (hex ? 2 : 0);
    Significand s = {0};
    bool dot = false, any = false;
    while (*p) {
        if (*p == '.' && !dot) {
            dot = true;
            p++;
            continue;
        }
        int d = digit_value(*p);
        if (d < 0 || (!hex && d >= 10)) {
            break;
        }
        any = true;
        append_digit(&s, d, hex, dot);
        p++;
    }
    if (!any) {
        fail(c, &t->loc, "missing significand");
    }
    int64_t exp = 0;
    if (*p && strchr(hex ? "pP" : "eE", *p)) {
        p++;
        bool neg = *p == '-';
        if (neg || *p == '+') {
            p++;
        }
        if (!isdigit((unsigned char)*p)) {
            fail(c, &t->loc, "missing exponent");
        }
        while (isdigit((unsigned char)*p)) {
            if (exp < INT64_MAX / 64) {
                exp = exp * 10 + (*p - '0');
            }
            p++;
        }
        if (neg) {
            exp = -exp;
        }
    } else if (hex || !dot) {
        fail(c, &t->loc, "missing floating exponent");
    }
    TypeKind kind = TY_DOUBLE;
    if (*p == 'f' || *p == 'F') {
        kind = TY_FLOAT;
        p++;
    } else if (*p == 'l' || *p == 'L') {
        kind = TY_LDOUBLE;
        p++;
    }
    if (*p) {
        fail(c, &t->loc, "invalid floating suffix");
    }
    Type *type = primitive(c, kind);
    int e = finish_digits(&s, hex, exp);
    Big a, b;
    e = ratio(&a, &b, s.digits, s.count, hex ? 16 : 10, e);
    return (Number){type, pack(&a, &b, e, 0, fraction(type))};
}
Number number(Context *c, Token *t, bool pp) {
    const char *p = t->text;
    bool hex = p[0] == '0' && (p[1] == 'x' || p[1] == 'X');
    if (strpbrk(p, hex ? ".pP" : ".eE")) {
        if (pp) {
            fail(c, &t->loc, "floating constant in preprocessor expression");
        }
        return real(c, t, hex);
    }
    unsigned base = hex ? 16 : *p == '0' ? 8 : 10;
    if (hex) {
        p += 2;
    }
    const char *start = p;
    uint64_t x = 0;
    while (*p) {
        int d = digit_value(*p);
        if (d < 0 || (unsigned)d >= base) {
            break;
        }
        if (x > (UINT64_MAX - (unsigned)d) / base) {
            fail(c, &t->loc, "integer constant out of range");
        }
        x = x * base + (unsigned)d;
        p++;
    }
    if (p == start) {
        fail(c, &t->loc, "missing integer digits");
    }
    bool u = false;
    int longs = 0;
    while (*p) {
        if ((*p == 'u' || *p == 'U') && !u) {
            u = true;
            p++;
        } else if ((*p == 'l' || *p == 'L') && !longs) {
            char ch = *p++;
            longs = 1;
            if (*p == ch) {
                longs++;
                p++;
            }
        } else {
            fail(c, &t->loc, "invalid integer constant '%s'", t->raw);
        }
    }
    for (int rank = longs; rank <= 2; rank++) {
        uint64_t limit = rank || pp ? UINT64_MAX : UINT32_MAX;
        TypeKind k = (TypeKind)(TY_INT + 2 * rank);
        if (!u && x <= limit / 2) {
            return (Number){primitive(c, k), x};
        }
        if ((u || base != 10) && x <= limit) {
            return (Number){primitive(c, (TypeKind)(k + 1)), x};
        }
    }
    fail(c, &t->loc, "integer constant has no representable type");
}

static char prefix(Token *t) {
    return t->text[0] == '"' || t->text[0] == '\'' ? 0 : t->text[1] == '8' ? '8' : t->text[0];
}
static Type *element_type(Context *c, char prefix) {
    return primitive(c, prefix == 'L'   ? TY_INT
                        : prefix == 'u' ? TY_USHORT
                        : prefix == 'U' ? TY_UINT
                                        : TY_CHAR);
}
static uint32_t escape(Context *c, Token *t, const char **s, unsigned width) {
    const char *p = *s + 1;
    const char *esc = "abfnrtv\\'\"?";
    const char *found = strchr(esc, *p);
    if (found) {
        *s = p + 1;
        return (unsigned char)"\a\b\f\n\r\t\v\\'\"?"[found - esc];
    }
    bool hex = *p == 'x';
    if (hex) {
        p++;
    }
    const char *start = p;
    unsigned base = hex ? 16 : 8;
    uint32_t cp = 0, limit = UINT32_MAX >> (32 - width);
    while (hex || p - start < 3) {
        int d = digit_value(*p);
        if (d < 0 || (unsigned)d >= base) {
            break;
        }
        if (cp > (limit - (unsigned)d) / base) {
            fail(c, &t->loc, "escape out of range");
        }
        cp = cp * base + (unsigned)d;
        p++;
    }
    if (p == start) {
        fail(c, &t->loc, "invalid escape");
    }
    *s = p;
    return cp;
}
static void decode(Context *c, Token *t, Type *elem, Bytes *b) {
    const char *p = t->text + (prefix(t) == '8' ? 2 : prefix(t) ? 1 : 0);
    char end = *p++;
    size_t width = elem->size;
    while (*p != end) {
        if (*p == '\\' && p[1] != 'u' && p[1] != 'U') {
            uint32_t x = escape(c, t, &p, (unsigned)(width * 8));
            put_le(c, b, x, width);
            continue;
        }
        uint32_t cp = *p == '\\' ? ucn_read(c, &t->loc, &p) : utf_read(c, &t->loc, &p);
        if (width == 1) {
            utf_write(c, b, cp);
        } else if (width == 2 && cp >= 65536) {
            cp -= 65536;
            put_le(c, b, 0xd800 + (cp >> 10), 2);
            put_le(c, b, 0xdc00 + (cp & 1023), 2);
        } else {
            put_le(c, b, cp, width);
        }
    }
}
Number character(Context *c, Token *t) {
    char pre = prefix(t);
    Type *elem = element_type(c, pre);
    Bytes b = {0};
    decode(c, t, elem, &b);
    if (!b.len || (pre && b.len != elem->size)) {
        fail(c, &t->loc, "invalid character constant");
    }
    uint32_t x = 0;
    for (size_t i = 0; i < b.len; i++) {
        x = (x << 8) | b.data[pre ? b.len - 1 - i : i];
    }
    if (!pre && b.len == 1 && x >= 128) {
        x |= UINT32_C(0xffffff00);
    }
    return (Number){pre ? elem : primitive(c, TY_INT), x};
}
Bytes strings(Context *c, Token **tokens, size_t count, Type **element) {
    char enc = 0;
    for (size_t i = 0; i < count; i++) {
        char pre = prefix(tokens[i]);
        if (enc && pre && enc != pre) {
            fail(c, &tokens[i]->loc, "conflicting string literal prefixes");
        }
        if (pre) {
            enc = pre;
        }
    }
    *element = element_type(c, enc);
    Bytes b = {0};
    for (size_t i = 0; i < count; i++) {
        decode(c, tokens[i], *element, &b);
    }
    put_le(c, &b, 0, (*element)->size);
    return b;
}

typedef struct {
    bool sign;
    uint64_t mag;
    int exp;
} Parts;
static Parts unpack(Context *c, Number a, const Loc *at) {
    bool sign = !a.type->unsign && (a.bits & signbit_of(a.type));
    if (integer(a.type)) {
        uint64_t mask = signbit_of(a.type) * 2 - 1;
        return (Parts){sign, (sign ? 0 - a.bits : a.bits) & mask, 0};
    }
    int f = (int)fraction(a.type);
    uint64_t v = a.bits & ~signbit_of(a.type);
    if (v >= infinity(f)) {
        fail(c, at, "nonfinite floating constant in arithmetic");
    }
    return (Parts){sign, mantissa(v, f), exponent(v, f)};
}
uint64_t fp_convert(Context *c, Number value, Type *dest, const Loc *at) {
    if (floating(value.type) && floating(dest)) {
        uint64_t mag = value.bits & ~signbit_of(value.type);
        uint64_t inf = value.type->size == 4 ? UINT64_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
        if (mag >= inf) {
            uint64_t result = dest->size == 4 ? UINT64_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
            if (mag > inf) {
                result |= UINT64_C(1) << (fraction(dest) - 1);
            }
            return result | ((value.bits & signbit_of(value.type)) ? signbit_of(dest) : 0);
        }
    }
    Parts p = unpack(c, value, at);
    if (floating(dest)) {
        Big a, b;
        init(&a, p.mag);
        init(&b, 1);
        return pack(&a, &b, p.exp, p.sign, fraction(dest));
    }
    if (p.exp >= 64 || (p.exp >= 0 && p.mag > (UINT64_MAX >> p.exp))) {
        fail(c, at, "floating conversion out of integer range");
    }
    uint64_t mag = p.exp >= 0 ? p.mag << p.exp : p.exp <= -64 ? 0 : p.mag >> -p.exp;
    uint64_t limit = signbit_of(dest);
    if (dest->unsign ? ((p.sign && mag) || mag > limit * 2 - 1) : mag > limit - !p.sign) {
        fail(c, at, "floating conversion out of integer range");
    }
    return p.sign ? 0 - mag : mag;
}
uint64_t fp_binary(Context *c, const char *op, Number a, Number b, const Loc *at) {
    uint64_t sign_mask = signbit_of(a.type);
    uint64_t inf = a.type->size == 4 ? UINT64_C(0x7f800000) : UINT64_C(0x7ff0000000000000);
    uint64_t quiet = nan_value(fraction(a.type));
    uint64_t ma = a.bits & ~sign_mask, mb = b.bits & ~sign_mask;
    uint64_t negative = (a.bits ^ b.bits) & sign_mask;
    if (ma >= inf || mb >= inf) {
        bool unordered = ma > inf || mb > inf;
        if (same(op, "+") || same(op, "-")) {
            if (same(op, "-")) {
                b.bits ^= sign_mask;
            }
            if (unordered || (ma == inf && mb == inf && a.bits != b.bits)) {
                return quiet;
            }
            return ma == inf ? a.bits : b.bits;
        }
        if (same(op, "*")) {
            return unordered || !ma || !mb ? quiet : negative | inf;
        }
        if (same(op, "/")) {
            return unordered || (ma == inf && mb == inf) ? quiet : negative | (ma == inf ? inf : 0);
        }
        if (unordered) {
            return same(op, "!=");
        }
        bool eq = a.bits == b.bits;
        bool lt = !eq && (negative             ? (a.bits & sign_mask) != 0
                          : a.bits & sign_mask ? ma > mb
                                               : ma < mb);
        return same(op, "==")   ? eq
               : same(op, "!=") ? !eq
               : same(op, "<")  ? lt
               : same(op, ">")  ? !lt && !eq
               : same(op, "<=") ? lt || eq
                                : !lt;
    }
    Parts x = unpack(c, a, at), y = unpack(c, b, at);
    Big p, q, den;
    init(&p, x.mag);
    init(&q, y.mag);
    init(&den, 1);
    bool sign = x.sign != y.sign;
    int e = x.exp + y.exp;
    if (same(op, "/")) {
        if (!y.mag) {
            return x.mag ? inf | negative : quiet;
        }
        init(&den, y.mag);
        e = x.exp - y.exp;
    } else if (same(op, "*")) {
        product(&p, x.mag, y.mag);
    } else {
        e = x.exp < y.exp ? x.exp : y.exp;
        shift(&p, &p, x.exp - e);
        shift(&q, &q, y.exp - e);
        int cmp = compare(&p, &q);
        if (!same(op, "+") && !same(op, "-")) {
            if (!p.n && !q.n) {
                cmp = 0;
            } else if (sign) {
                cmp = x.sign ? -1 : 1;
            } else if (x.sign) {
                cmp = -cmp;
            }
            return same(op, "==")   ? cmp == 0
                   : same(op, "!=") ? cmp != 0
                   : same(op, "<")  ? cmp < 0
                   : same(op, ">")  ? cmp > 0
                   : same(op, "<=") ? cmp <= 0
                                    : cmp >= 0;
        }
        if (same(op, "-")) {
            y.sign = !y.sign;
        }
        bool subtract = x.sign != y.sign;
        sign = cmp < 0 ? y.sign : x.sign;
        Big *large = cmp < 0 ? &q : &p, *small = cmp < 0 ? &p : &q;
        combine(large, small, subtract);
        return pack(large, &den, e, sign && (large->n || !subtract), fraction(a.type));
    }
    return pack(&p, &den, e, sign, fraction(a.type));
}
