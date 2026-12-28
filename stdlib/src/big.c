/* SPDX-License-Identifier: Apache-2.0 */
#include "fp.h"
#include "../../runtime/ratio.h"
static U rounded_result(Big *a, Big *b, int exp, int neg, int f) {
    int prior = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    U r = pack(a, b, exp, neg, f);
    if (fetestexcept(FE_UNDERFLOW | FE_OVERFLOW)) {
        errno = ERANGE;
    }
    feraiseexcept(prior);
    return r;
}
U __dc_binary(const char *digits, int n, int base, int e, int neg, int f) {
    Big a, b;
    if (!n) {
        return neg ? sign_mask(f) : 0;
    }
    e = ratio(&a, &b, digits, n, base, e);
    return rounded_result(&a, &b, e, neg, f);
}
static U fused(U x, U y, U z, int f) {
    U s = sign_mask(f), inf = infinity(f);
    int neg = !!((x ^ y) & s), nz = !!(z & s);
    x &= s - 1;
    y &= s - 1;
    z &= s - 1;
    if (signaling(x, f) || signaling(y, f) || signaling(z, f)) {
        feraiseexcept(FE_INVALID);
    }
    if ((!x && y == inf) || (!y && x == inf) ||
        ((x == inf || y == inf) && x <= inf && y <= inf && z == inf && neg != nz)) {
        __dc_domain();
        return nan_value(f);
    }
    if (x > inf || y > inf || z > inf) {
        return nan_value(f);
    }
    if (x == inf || y == inf) {
        return inf | (neg ? s : 0);
    }
    if (z == inf) {
        return z | (nz ? s : 0);
    }
    Big a, b, den;
    init(&den, 1);
    product(&a, mantissa(x, f), mantissa(y, f));
    init(&b, mantissa(z, f));
    int e = exponent(x, f) + exponent(y, f), k = exponent(z, f);
    if (e > k) {
        shift(&a, &a, e - k);
        e = k;
    } else {
        shift(&b, &b, k - e);
    }
    if (neg != nz) {
        int cmp = compare(&a, &b);
        if (!cmp) {
            return fegetround() == FE_DOWNWARD ? s : 0;
        }
        if (cmp < 0) {
            combine(&b, &a, 1);
            return rounded_result(&b, &den, e, nz, f);
        }
    }
    combine(&a, &b, neg != nz);
    return rounded_result(&a, &den, e, neg, f);
}
double fma(double x, double y, double z) {
    return real(fused(bits(x), bits(y), bits(z), 52));
}
float fmaf(float x, float y, float z) {
    return single((unsigned)fused(raw(x), raw(y), raw(z), 23));
}
long double fmal(long double x, long double y, long double z) {
    return fma(x, y, z);
}

/* The integer root has f+1 bits. Compare against the square of
   the half-integer midpoint before the only rounding step. */
static U root(U x, int f) {
    if (!(x & (sign_mask(f) - 1)) || x == infinity(f)) {
        return x;
    }
    if ((x & (sign_mask(f) - 1)) > infinity(f)) {
        if (signaling(x & (sign_mask(f) - 1), f)) {
            feraiseexcept(FE_INVALID);
        }
        return nan_value(f);
    }
    if (x & sign_mask(f)) {
        __dc_domain();
        return nan_value(f);
    }
    int e = exponent(x, f) + f;
    U m = mantissa(x, f);
    while (m < unit(f)) {
        m <<= 1;
        e--;
    }
    if (e % 2) {
        m <<= 1;
        e--;
    }
    Big a, b;
    init(&a, m);
    shift(&a, &a, f);
    U r = 0;
    for (int i = f; i >= 0; i--) {
        U v = r | unit(i);
        product(&b, v, v);
        if (compare(&b, &a) <= 0) {
            r = v;
        }
    }
    product(&b, r, r);
    if (compare(&b, &a)) {
        shift(&a, &a, 2);
        product(&b, r * 2 + 1, r * 2 + 1);
        if (fegetround() == FE_UPWARD || (fegetround() == FE_TONEAREST && compare(&a, &b) > 0)) {
            r++;
        }
        feraiseexcept(FE_INEXACT);
    }
    return ((U)(e / 2 + bias(f) - 1) << f) + r;
}
double sqrt(double x) {
    return real(root(bits(x), 52));
}
float sqrtf(float x) {
    return single((unsigned)root(raw(x), 23));
}
long double sqrtl(long double x) {
    return sqrt(x);
}
double scalbln(double x, long n) {
    if (!isfinite(x) || !x || !n) {
        return x;
    }
    U v = bits(x) & ~SIGN;
    Big a, b;
    init(&a, mantissa(v, 52));
    init(&b, 1);
    int e = n > 2200 ? 2200 : n < -2200 ? -2200 : (int)n;
    return real(rounded_result(&a, &b, e + exponent(v, 52), signbit(x), 52));
}
double scalbn(double x, int n) {
    return scalbln(x, n);
}
double ldexp(double x, int n) {
    return scalbln(x, n);
}
