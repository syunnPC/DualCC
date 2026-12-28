/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DC_FORMAT_H
#define DC_FORMAT_H
#include "internal.h"
#include <ctype.h>
typedef struct {
    const void *fmt;
    size_t i;
    int wide;
} Format;
enum { NORMAL, HH, H, L, LL, J, Z, T, CAP_L };
static inline int peek(Format *p) {
    return p->wide ? ((const wchar_t *)p->fmt)[p->i] : ((const unsigned char *)p->fmt)[p->i];
}
static inline int next(Format *p) {
    int c = peek(p);
    if (c) {
        p->i++;
    }
    return c;
}
static inline int match(Format *p, int c) {
    if (peek(p) != c) {
        return 0;
    }
    p->i++;
    return 1;
}
static inline int number(Format *p) {
    int n = 0;
    while (isdigit(peek(p))) {
        int d = next(p) - '0';
        n = n > (INT_MAX - d) / 10 ? INT_MAX : 10 * n + d;
    }
    return n;
}
static inline int length_code(Format *p) {
    if (match(p, 'l')) {
        return match(p, 'l') ? LL : L;
    }
    if (match(p, 'h')) {
        return match(p, 'h') ? HH : H;
    }
    if (match(p, 'j')) {
        return J;
    }
    if (match(p, 'z')) {
        return Z;
    }
    if (match(p, 't')) {
        return T;
    }
    if (match(p, 'L')) {
        return CAP_L;
    }
    return NORMAL;
}
static inline void store_int(va_list ap, int length, int uns, unsigned long v) {
    if (uns) {
        switch (length) {
            case HH:
                *va_arg(ap, unsigned char *) = (unsigned char)v;
                break;
            case H:
                *va_arg(ap, unsigned short *) = (unsigned short)v;
                break;
            case LL:
                *va_arg(ap, unsigned long long *) = v;
                break;
            case NORMAL:
                *va_arg(ap, unsigned *) = (unsigned)v;
                break;
            default:
                *va_arg(ap, unsigned long *) = v;
                break;
        }
    } else {
        switch (length) {
            case HH:
                *va_arg(ap, signed char *) = (signed char)v;
                break;
            case H:
                *va_arg(ap, short *) = (short)v;
                break;
            case LL:
                *va_arg(ap, long long *) = (long long)v;
                break;
            case NORMAL:
                *va_arg(ap, int *) = (int)v;
                break;
            default:
                *va_arg(ap, long *) = (long)v;
                break;
        }
    }
}
#endif
