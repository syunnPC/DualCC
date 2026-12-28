/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <uchar.h>
static size_t invalid(mbstate_t *p) {
    memset(p, 0, sizeof *p);
    errno = EILSEQ;
    return (size_t)-1;
}
int mbsinit(const mbstate_t *p) {
    return !p || (!p->__need && !p->__surrogate);
}
wint_t btowc(int c) {
    return (unsigned)c < 128 ? (unsigned)c : WEOF;
}
int wctob(wint_t c) {
    return c < 128 ? (int)c : EOF;
}
size_t __dc_decode(unsigned *out, const char *s, size_t n, mbstate_t *p, size_t max) {
    if (!s) {
        s = "";
        n = 1;
        out = NULL;
    }
    for (size_t i = 0; i < n; i++) {
        unsigned c = (unsigned char)s[i];
        if (p->__need) {
            if ((c & 192) != 128 ||
                (p->__min == 2048 && p->__need == 2 &&
                 ((!p->__code && c < 160) || (p->__code == 13 && c >= 160))) ||
                (p->__need == 3 && ((!p->__code && c < 144) || (p->__code == 4 && c >= 144)))) {
                return invalid(p);
            }
            p->__code = (p->__code << 6) | (c & 63);
            if (--p->__need) {
                continue;
            }
            c = p->__code;
            if (c < p->__min || c > 0x10ffff || (c >= 0xd800 && c < 0xe000)) {
                return invalid(p);
            }
            p->__code = p->__min = 0;
        } else if (c >= 128) {
            if (c < 194 || c > 244 || max == 1) {
                return invalid(p);
            }
            p->__need = c < 224 ? 1 : c < 240 ? 2 : 3;
            p->__min = c < 224 ? 128 : c < 240 ? 2048 : 65536;
            p->__code = c & (63u >> p->__need);
            continue;
        }
        if (out) {
            *out = c;
        }
        return c ? i + 1 : 0;
    }
    return (size_t)-2;
}
size_t mbrtoc32(char32_t *restrict out, const char *restrict s, size_t n, mbstate_t *restrict p) {
    static mbstate_t state;
    return __dc_decode(out, s, n, p ? p : &state, MB_CUR_MAX);
}
size_t mbrtowc(wchar_t *restrict out, const char *restrict s, size_t n, mbstate_t *restrict p) {
    static mbstate_t state;
    unsigned c;
    size_t k = __dc_decode(&c, s, n, p ? p : &state, MB_CUR_MAX);
    if (out && s && k <= 4) {
        *out = (int)c;
    }
    return k;
}
size_t mbrlen(const char *restrict s, size_t n, mbstate_t *restrict p) {
    static mbstate_t state;
    return __dc_decode(NULL, s, n, p ? p : &state, MB_CUR_MAX);
}
size_t mbrtoc16(char16_t *restrict out, const char *restrict s, size_t n, mbstate_t *restrict p) {
    static mbstate_t state;
    if (!p) {
        p = &state;
    }
    if (!s) {
        out = NULL;
    }
    if (p->__surrogate) {
        if (out) {
            *out = (char16_t)p->__surrogate;
        }
        p->__surrogate = 0;
        return (size_t)-3;
    }
    unsigned c = 0;
    size_t k = __dc_decode(&c, s, n, p, MB_CUR_MAX);
    if (k <= 4) {
        if (c >= 65536) {
            c -= 65536;
            p->__surrogate = 0xdc00 + (c & 1023);
            c = 0xd800 + (c >> 10);
        }
        if (out) {
            *out = (char16_t)c;
        }
    }
    return k;
}
size_t __dc_encode(char *s, unsigned c, mbstate_t *p, size_t max) {
    if (!s) {
        memset(p, 0, sizeof *p);
        return 1;
    }
    if (c < 128) {
        s[0] = (char)c;
        return 1;
    }
    if (c > 0x10ffff || (c >= 0xd800 && c < 0xe000) || max == 1) {
        return invalid(p);
    }
    int k = c < 2048 ? 2 : c < 65536 ? 3 : 4;
    for (int i = k - 1; i; i--) {
        s[i] = (char)(128 | (c & 63));
        c >>= 6;
    }
    s[0] = (char)((k == 2 ? 192 : k == 3 ? 224 : 240) | c);
    return k;
}
size_t c32rtomb(char *restrict s, char32_t c, mbstate_t *restrict p) {
    static mbstate_t state;
    return __dc_encode(s, c, p ? p : &state, MB_CUR_MAX);
}
size_t wcrtomb(char *restrict s, wchar_t c, mbstate_t *restrict p) {
    static mbstate_t state;
    return __dc_encode(s, (unsigned)c, p ? p : &state, MB_CUR_MAX);
}
size_t c16rtomb(char *restrict s, char16_t c, mbstate_t *restrict p) {
    static mbstate_t state;
    if (!p) {
        p = &state;
    }
    if (!s) {
        c = 0;
    }
    if (p->__surrogate) {
        if (c < 0xdc00 || c >= 0xe000) {
            return invalid(p);
        }
        unsigned cp = 65536 + ((p->__surrogate - 0xd800) << 10) + (c - 0xdc00);
        p->__surrogate = 0;
        return __dc_encode(s, cp, p, MB_CUR_MAX);
    }
    if (c >= 0xd800 && c < 0xdc00) {
        p->__surrogate = c;
        return 0;
    }
    return __dc_encode(s, c, p, MB_CUR_MAX);
}
size_t mbsrtowcs(wchar_t *restrict dst, const char **restrict src, size_t len,
                 mbstate_t *restrict p) {
    static mbstate_t state;
    if (!p) {
        p = &state;
    }
    const char *s = *src;
    size_t i = 0;
    while (!dst || i < len) {
        wchar_t wc = 0;
        size_t n = mbrtowc(&wc, s, 4, p);
        if (n > 4) {
            if (dst) {
                *src = s;
            }
            return (size_t)-1;
        }
        if (dst) {
            dst[i] = wc;
        }
        if (!n) {
            s = NULL;
            break;
        }
        s += n;
        i++;
    }
    if (dst) {
        *src = s;
    }
    return i;
}
size_t wcsrtombs(char *restrict dst, const wchar_t **restrict src, size_t len,
                 mbstate_t *restrict p) {
    static mbstate_t state;
    if (!p) {
        p = &state;
    }
    const wchar_t *s = *src;
    size_t i = 0;
    while (!dst || i < len) {
        char buf[4];
        size_t n = wcrtomb(buf, *s, p);
        if (n > 4) {
            if (dst) {
                *src = s;
            }
            return (size_t)-1;
        }
        if (dst) {
            if (n > len - i) {
                break;
            }
            memcpy(dst + i, buf, n);
        }
        if (!*s) {
            s = NULL;
            break;
        }
        s++;
        i += n;
    }
    if (dst) {
        *src = s;
    }
    return i;
}
int mblen(const char *s, size_t n) {
    mbstate_t p = {0};
    size_t r = mbrlen(s, n, &p);
    return r > 4 ? -1 : (int)r;
}
int mbtowc(wchar_t *restrict d, const char *restrict s, size_t n) {
    mbstate_t p = {0};
    size_t r = mbrtowc(d, s, n, &p);
    return r > 4 ? -1 : (int)r;
}
int wctomb(char *s, wchar_t c) {
    mbstate_t p = {0};
    return s ? (int)wcrtomb(s, c, &p) : 0;
}
size_t mbstowcs(wchar_t *restrict d, const char *restrict s, size_t n) {
    mbstate_t p = {0};
    const char *cursor = s;
    return mbsrtowcs(d, &cursor, n, &p);
}
size_t wcstombs(char *restrict d, const wchar_t *restrict s, size_t n) {
    mbstate_t p = {0};
    const wchar_t *cursor = s;
    return wcsrtombs(d, &cursor, n, &p);
}
