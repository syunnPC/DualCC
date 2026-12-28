/* SPDX-License-Identifier: Apache-2.0 */
Buffer *M(cpy)(Buffer *restrict dst, const Buffer *restrict src, size_t n) {
    Code *d = dst;
    const Code *s = src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
    }
    return dst;
}
Buffer *M(move)(Buffer *dst, const Buffer *src, size_t n) {
    Code *d = dst;
    const Code *s = src;
    if ((uintptr_t)d > (uintptr_t)s) {
        while (n) {
            --n;
            d[n] = s[n];
        }
    } else {
        for (size_t i = 0; i < n; i++) {
            d[i] = s[i];
        }
    }
    return dst;
}
Buffer *M(set)(Buffer *dst, Value x, size_t n) {
    Code *d = dst;
    while (n--) {
        *d++ = (Code)x;
    }
    return dst;
}
Buffer *M(chr)(const Buffer *src, Value x, size_t n) {
    const Code *s = src;
    for (size_t i = 0; i < n; i++) {
        if (s[i] == (Code)x) {
            return (Buffer *)(s + i);
        }
    }
    return NULL;
}
int M(cmp)(const Buffer *x, const Buffer *y, size_t n) {
    const Code *a = x, *b = y;
    for (size_t i = 0; i < n; i++) {
        if (a[i] != b[i]) {
            return a[i] < b[i] ? -1 : 1;
        }
    }
    return 0;
}
size_t S(len)(const Unit *s) {
    size_t n = 0;
    while (s[n]) {
        ++n;
    }
    return n;
}
Unit *S(cpy)(Unit *restrict d, const Unit *restrict s) {
    return M(cpy)(d, s, S(len)(s) + 1);
}
Unit *S(ncpy)(Unit *restrict d, const Unit *restrict s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        d[i] = *s;
        if (*s) {
            s++;
        }
    }
    return d;
}
Unit *S(cat)(Unit *restrict d, const Unit *restrict s) {
    S(cpy)(d + S(len)(d), s);
    return d;
}
Unit *S(ncat)(Unit *restrict d, const Unit *restrict s, size_t n) {
    Unit *p = d + S(len)(d);
    while (n-- && *s) {
        *p++ = *s++;
    }
    *p = 0;
    return d;
}
int S(ncmp)(const Unit *a, const Unit *b, size_t n) {
    while (n--) {
        if (*a != *b) {
            return (Code)*a < (Code)*b ? -1 : 1;
        }
        if (!*a) {
            break;
        }
        a++;
        b++;
    }
    return 0;
}
int S(cmp)(const Unit *a, const Unit *b) {
    return S(ncmp)(a, b, SIZE_MAX);
}
int S(coll)(const Unit *a, const Unit *b) {
    return S(cmp)(a, b);
}
size_t S(xfrm)(Unit *restrict d, const Unit *restrict s, size_t n) {
    size_t len = S(len)(s);
    if (n) {
        M(cpy)(d, s, n > len ? len + 1 : n);
    }
    return len;
}
Unit *S(chr)(const Unit *s, Value x) {
    while (*s != (Unit)x) {
        if (!*s) {
            return NULL;
        }
        s++;
    }
    return (Unit *)s;
}
Unit *S(rchr)(const Unit *s, Value x) {
    const Unit *p = NULL;
    do {
        if (*s == (Unit)x) {
            p = s;
        }
    } while (*s++);
    return (Unit *)p;
}
size_t S(spn)(const Unit *s, const Unit *set) {
    size_t i = 0;
    while (s[i] && S(chr)(set, s[i])) {
        i++;
    }
    return i;
}
size_t S(cspn)(const Unit *s, const Unit *set) {
    size_t i = 0;
    while (s[i] && !S(chr)(set, s[i])) {
        i++;
    }
    return i;
}
Unit *S(pbrk)(const Unit *s, const Unit *set) {
    s += S(cspn)(s, set);
    return *s ? (Unit *)s : NULL;
}
Unit *S(str)(const Unit *s, const Unit *part) {
    size_t n = S(len)(part);
    if (!n) {
        return (Unit *)s;
    }
    for (; *s; s++) {
        if (!S(ncmp)(s, part, n)) {
            return (Unit *)s;
        }
    }
    return NULL;
}
static Unit *tokenize(Unit *s, const Unit *sep, Unit **p) {
    if (!s) {
        s = *p;
    }
    if (!s) {
        return NULL;
    }
    s += S(spn)(s, sep);
    if (!*s) {
        *p = NULL;
        return NULL;
    }
    Unit *q = s + S(cspn)(s, sep);
    if (*q) {
        *q++ = 0;
    }
    *p = q;
    return s;
}
