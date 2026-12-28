/* SPDX-License-Identifier: Apache-2.0 */
#include "fp.h"
double trunc(double x) {
    unsigned long v = bits(x);
    int e = (int)((v & ~SIGN) >> 52) - 1023;
    if (e < 0) {
        return real(v & SIGN);
    }
    if (e >= 52) {
        return x;
    }
    return real(v & ~((1UL << (52 - e)) - 1));
}
double floor(double x) {
    double t = trunc(x);
    return !isnan(x) && x < t ? t - 1 : t;
}
double ceil(double x) {
    double t = trunc(x);
    return !isnan(x) && x > t ? t + 1 : t;
}
double modf(double x, double *ip) {
    *ip = trunc(x);
    if (isinf(x)) {
        return copysign(0, x);
    }
    return copysign(x - *ip, x);
}
float modff(float x, float *ip) {
    double t;
    float r = (float)modf(x, &t);
    *ip = (float)t;
    return r;
}
long double modfl(long double x, long double *ip) {
    double t;
    double r = modf(x, &t);
    *ip = t;
    return r;
}
static double integral(double x, int mode) {
    if (!isfinite(x) || trunc(x) == x) {
        return x;
    }
    double t = trunc(x), d = fabs(x - t);
    if (mode == FE_UPWARD) {
        return ceil(x);
    }
    if (mode == FE_DOWNWARD) {
        return floor(x);
    }
    if (mode == FE_TOWARDZERO) {
        return t;
    }
    return d > 0.5 || (d == 0.5 && (mode == 4 || ((long)t & 1))) ? t + copysign(1, x) : t;
}
double round(double x) {
    return integral(x, 4);
}
double nearbyint(double x) {
    int old = fetestexcept(FE_INEXACT);
    double r = integral(x, fegetround());
    fesetexceptflag(&old, FE_INEXACT);
    return r;
}
double rint(double x) {
    double r = integral(x, fegetround());
    if (isfinite(x) && r != x) {
        feraiseexcept(FE_INEXACT);
    }
    return r;
}
static long checked(double x) {
    if (!isfinite(x) || x >= 0x1p63 || x < -0x1p63) {
        __dc_domain();
        return LONG_MIN;
    }
    return (long)x;
}
long lrint(double x) {
    return checked(rint(x));
}
long long llrint(double x) {
    return lrint(x);
}
long lround(double x) {
    return checked(round(x));
}
long long llround(double x) {
    return lround(x);
}
/* Subtract aligned significands. Each subtraction is exact, including
   at the boundary between normal and subnormal remainders. */
static double reduce(double x, double y, int *quo, int nearest) {
    *quo = 0;
    if (isnan(x) || isnan(y)) {
        return x + y;
    }
    if (!y || isinf(x)) {
        return __dc_domain();
    }
    if (isinf(y) || !x) {
        return x;
    }
    double a = fabs(x), b = fabs(y);
    unsigned q = 0;
    int k = ilogb(a) - ilogb(b);
    for (; k >= 0; k--) {
        double d = scalbn(b, k);
        q <<= 1;
        if (a >= d) {
            a -= d;
            q++;
        }
    }
    /* Doubling is exact below the overflow threshold. Above it, the
       remainder already exceeds half of every finite divisor. */
    if (nearest && a && (a > DBL_MAX / 2 || a + a > b || (a + a == b && (q & 1)))) {
        q++;
        a -= b;
    }
    *quo = signbit(x) != signbit(y) ? -(int)(q & 127) : (int)(q & 127);
    if (!a) {
        return copysign(0, x);
    }
    return signbit(x) ? -a : a;
}
double fmod(double x, double y) {
    int q;
    return reduce(x, y, &q, 0);
}
double remainder(double x, double y) {
    int q;
    return reduce(x, y, &q, 1);
}
double remquo(double x, double y, int *q) {
    return reduce(x, y, q, 1);
}
