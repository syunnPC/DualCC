/* SPDX-License-Identifier: Apache-2.0 */
#include "fp.h"
int __dc_class(double x) {
    unsigned long v = bits(x) & ~SIGN;
    return v > INF_BITS    ? FP_NAN
           : v == INF_BITS ? FP_INFINITE
           : !v            ? FP_ZERO
           : v >> 52       ? FP_NORMAL
                           : FP_SUBNORMAL;
}
int __dc_classf(float x) {
    unsigned v = raw(x) & 0x7fffffff;
    return v > 0x7f800000    ? FP_NAN
           : v == 0x7f800000 ? FP_INFINITE
           : !v              ? FP_ZERO
           : v >> 23         ? FP_NORMAL
                             : FP_SUBNORMAL;
}
int __dc_sign(double x) {
    return bits(x) >> 63;
}
int __dc_signf(float x) {
    return raw(x) >> 31;
}
int __dc_cmp(double x, double y) {
    return isnan(x) || isnan(y) ? 0 : x < y ? 1 : x > y ? 4 : 2;
}
double __dc_domain(void) {
    errno = EDOM;
    feraiseexcept(FE_INVALID);
    return real(QUIET_BITS);
}
double __dc_pole(double s) {
    errno = ERANGE;
    feraiseexcept(FE_DIVBYZERO);
    return copysign(HUGE_VAL, s);
}
double fabs(double x) {
    return real(bits(x) & ~SIGN);
}
double copysign(double x, double y) {
    return real((bits(x) & ~SIGN) | (bits(y) & SIGN));
}
double nan(const char *s) {
    char *p;
    int saved = errno;
    unsigned long v = strtoul(s, &p, 0);
    errno = saved;
    return real(QUIET_BITS | (*p ? 0 : v & 0x7ffffffffffffUL));
}
float nanf(const char *s) {
    return single(0x7fc00000 | (unsigned)(bits(nan(s)) & 0x3fffff));
}
long double nanl(const char *s) {
    return nan(s);
}
double fmin(double x, double y) {
    if (isnan(y)) {
        return x;
    }
    if (isnan(x)) {
        return y;
    }
    return x < y || (x == y && signbit(x)) ? x : y;
}
double fmax(double x, double y) {
    if (isnan(y)) {
        return x;
    }
    if (isnan(x)) {
        return y;
    }
    return x > y || (x == y && !signbit(x)) ? x : y;
}
double fdim(double x, double y) {
    if (isnan(x) || isnan(y)) {
        return x + y;
    }
    if (x <= y) {
        return 0;
    }
    double d = x - y;
    if (isinf(d) && isfinite(x) && isfinite(y)) {
        errno = ERANGE;
    }
    return d;
}
int ilogb(double x) {
    unsigned long v = bits(x) & ~SIGN;
    if (v >= INF_BITS || !v) {
        __dc_domain();
        return v ? INT_MAX : FP_ILOGB0;
    }
    if (v >> 52) {
        return (int)(v >> 52) - 1023;
    }
    int e = -1022;
    while (v < (1UL << 52)) {
        v <<= 1;
        e--;
    }
    return e;
}
double logb(double x) {
    if (isnan(x)) {
        return x;
    }
    if (isinf(x)) {
        return HUGE_VAL;
    }
    if (!x) {
        return __dc_pole(-1);
    }
    return ilogb(x);
}
double frexp(double x, int *e) {
    *e = 0;
    if (!x || !isfinite(x)) {
        return x;
    }
    *e = ilogb(x) + 1;
    if (fpclassify(x) == FP_SUBNORMAL) {
        x *= 0x1p54;
    }
    return real((bits(x) & (SIGN | 0xfffffffffffffUL)) | (1022UL << 52));
}
static void step_range(int type) {
    if (type == FP_INFINITE || type == FP_SUBNORMAL || type == FP_ZERO) {
        errno = ERANGE;
        feraiseexcept(FE_INEXACT | (type == FP_INFINITE ? FE_OVERFLOW : FE_UNDERFLOW));
    }
}
double nextafter(double x, double y) {
    if (isnan(x) || isnan(y)) {
        return x + y;
    }
    if (x == y) {
        return y;
    }
    unsigned long v = bits(x);
    if (!x) {
        v = (bits(y) & SIGN) | 1;
    } else if ((x < y) != signbit(x)) {
        v++;
    } else {
        v--;
    }
    double z = real(v);
    step_range(fpclassify(z));
    return z;
}
double nexttoward(double x, long double y) {
    return nextafter(x, y);
}
long double nextafterl(long double x, long double y) {
    return nextafter(x, y);
}
long double nexttowardl(long double x, long double y) {
    return nextafter(x, y);
}
float nexttowardf(float x, long double y) {
    if (isnan(x) || isnan(y)) {
        return (float)(x + y);
    }
    if (x == y) {
        return (float)y;
    }
    unsigned v = raw(x);
    if (!x) {
        v = signbit(y) ? 0x80000001 : 1;
    } else if ((x < y) != signbit(x)) {
        v++;
    } else {
        v--;
    }
    step_range(fpclassify(single(v)));
    return single(v);
}
float nextafterf(float x, float y) {
    return nexttowardf(x, y);
}
