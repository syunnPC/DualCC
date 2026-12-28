/* SPDX-License-Identifier: Apache-2.0 */
#include "extended.h"
/* log(m) = 2 atanh((m-1)/(m+1)), with 1/sqrt(2) <= m <= sqrt(2).
   The omitted terms after degree 41 sum to less than 2^-110. */
Pair __dc_log(double x) {
    int e;
    double m = frexp(x, &e);
    if (m < 0x1.6a09e667f3bcdp-1) {
        m *= 2;
        e--;
    }
    Pair d = sum(m, 1), z = quotient(pair(m - 1, 0), d.h);
    z = sum(z.h, z.l - z.h * d.l / d.h);
    Pair t = multiply(z, z), p = pair(0, 0);
    for (int i = 41; i > 0; i -= 2) {
        p = add(multiply(t, p), quotient(pair(1, 0), i));
    }
    return add(times(multiply(p, z), 2), times(pair(LN2, LN2_TAIL), e));
}
double log(double x) {
    if (isnan(x)) {
        return x;
    }
    if (!x) {
        return __dc_pole(-1);
    }
    if (x < 0) {
        return __dc_domain();
    }
    if (isinf(x)) {
        return x;
    }
    return __dc_log(x).h;
}
double log2(double x) {
    if (!isfinite(x) || x <= 0) {
        return log(x);
    }
    return multiply(__dc_log(x), pair(0x1.71547652b82fep0, 0x1.777d0ffda0d24p-56)).h;
}
double log10(double x) {
    if (!isfinite(x) || x <= 0) {
        return log(x);
    }
    return multiply(__dc_log(x), pair(0x1.bcb7b1526e50ep-2, 0x1.95355baaafad3p-57)).h;
}
double log1p(double x) {
    if (isnan(x) || fabs(x) < 0x1p-54) {
        return x;
    }
    if (x <= -1 || isinf(x)) {
        return log(1 + x);
    }
    Pair u = sum(1, x);
    return add(__dc_log(u.h), pair(u.l / u.h, 0)).h;
}
static Pair series(Pair r) {
    Pair p = pair(1, 0);
    for (int i = 20; i >= 2; i--) {
        p = add(pair(1, 0), quotient(multiply(r, p), i));
    }
    return multiply(p, r);
}
double __dc_exp(Pair x) {
    if (x.h > 710) {
        return scalbn(1, 1024);
    }
    if (x.h < -746) {
        return scalbn(1, -1100);
    }
    int k = (int)round(x.h / LN2);
    Pair r = add(x, times(pair(-LN2, -LN2_TAIL), k));
    Pair a = add(pair(1, 0), series(r));
    return scalbn(a.h, k);
}
double exp(double x) {
    if (isnan(x)) {
        return x;
    }
    if (isinf(x)) {
        return x < 0 ? 0 : x;
    }
    return __dc_exp(pair(x, 0));
}
double exp2(double x) {
    if (!isfinite(x)) {
        return exp(x);
    }
    if (fabs(x) > 1500) {
        return scalbn(1, x > 0 ? 1500 : -1500);
    }
    if (trunc(x) == x) {
        return scalbn(1, (int)x);
    }
    return __dc_exp(times(pair(LN2, LN2_TAIL), x));
}
double expm1(double x) {
    if (isnan(x) || fabs(x) < 0x1p-54) {
        return x;
    }
    if (x < -40) {
        return -1;
    }
    if (fabs(x) < 0.75) {
        return series(pair(x, 0)).h;
    }
    return exp(x) - 1;
}
double pow(double x, double y) {
    if (!y || x == 1) {
        return 1;
    }
    if (isnan(x) || isnan(y)) {
        return x + y;
    }
    double a = fabs(x);
    if (isinf(y)) {
        if (a == 1) {
            return 1;
        }
        return (a > 1) == (y > 0) ? HUGE_VAL : 0;
    }
    int whole = trunc(y) == y, odd = whole && fabs(y) < 0x1p53 && ((long)y & 1),
        neg = signbit(x) && odd;
    if (!x) {
        if (y < 0) {
            return __dc_pole(neg ? -1 : 1);
        }
        return neg ? -0.0 : 0.0;
    }
    if (isinf(x)) {
        double z = y < 0 ? 0 : HUGE_VAL;
        return neg ? -z : z;
    }
    if (x < 0 && !whole) {
        return __dc_domain();
    }
    if (a == 1) {
        return neg ? -1 : 1;
    }
    if (y == 1) {
        return x;
    }
    if (y == 0.5) {
        return sqrt(a);
    }
    if (fabs(y) > 0x1p65) {
        return scalbn(1, (a > 1) == (y > 0) ? 1100 : -1100);
    }
    double z = __dc_exp(times(__dc_log(a), y));
    return neg ? -z : z;
}
double cbrt(double x) {
    if (!isfinite(x) || !x) {
        return x;
    }
    int e;
    double m = frexp(fabs(x), &e);
    int k = e / 3;
    m = scalbn(m, e - 3 * k);
    double t = 1;
    for (int i = 0; i < 9; i++) {
        t = (2 * t + m / (t * t)) / 3;
    }
    double sq = t * t;
    double err = fma(-sq, t, m) - fma(t, t, -sq) * t;
    return copysign(scalbn(t + err / (3 * sq), k), x);
}
double hypot(double x, double y) {
    x = fabs(x);
    y = fabs(y);
    if (isinf(x) || isinf(y)) {
        return HUGE_VAL;
    }
    if (isnan(x) || isnan(y)) {
        return x + y;
    }
    double a = fmax(x, y), b = fmin(x, y);
    if (!b || ilogb(a) - ilogb(b) > 55) {
        return a;
    }
    int k = ilogb(a);
    a = scalbn(a, -k);
    b = scalbn(b, -k);
    return scalbn(sqrt(fma(a, a, b * b)), k);
}
double sinh(double x) {
    if (!isfinite(x) || fabs(x) < 0x1p-27) {
        return x;
    }
    double a = fabs(x);
    if (a > 20) {
        return copysign(__dc_exp(add(pair(a, 0), pair(-LN2, -LN2_TAIL))), x);
    }
    double t = expm1(a);
    return copysign((t + t / (1 + t)) * 0.5, x);
}
double cosh(double x) {
    if (!isfinite(x)) {
        return fabs(x);
    }
    double a = fabs(x);
    if (a > 20) {
        return __dc_exp(add(pair(a, 0), pair(-LN2, -LN2_TAIL)));
    }
    double t = exp(a);
    return 0.5 * (t + 1 / t);
}
double tanh(double x) {
    if (isnan(x) || !x) {
        return x;
    }
    if (fabs(x) > 20) {
        return copysign(1, x);
    }
    double t = expm1(2 * fabs(x));
    return copysign(t / (t + 2), x);
}
double asinh(double x) {
    if (!isfinite(x) || fabs(x) < 0x1p-27) {
        return x;
    }
    double a = fabs(x);
    return copysign(a > 0x1p28 ? log(a) + LN2 : log1p(a + a * a / (1 + hypot(1, a))), x);
}
double acosh(double x) {
    if (isnan(x) || x == HUGE_VAL) {
        return x;
    }
    if (x < 1) {
        return __dc_domain();
    }
    return x > 0x1p28 ? log(x) + LN2 : log1p((x - 1) + sqrt((x - 1) * (x + 1)));
}
double atanh(double x) {
    if (isnan(x) || !x) {
        return x;
    }
    double a = fabs(x);
    if (a > 1) {
        return __dc_domain();
    }
    if (a == 1) {
        return __dc_pole(x);
    }
    return copysign(0.5 * log1p(2 * a / (1 - a)), x);
}
