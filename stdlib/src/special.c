/* SPDX-License-Identifier: Apache-2.0 */
#include "extended.h"
static double error_function(double x, int complement) {
    if (isnan(x)) {
        return x;
    }
    double a = fabs(x);
    if (a < 0x1p-28) {
        return complement ? 1 - x * 0x1.20dd750429b6dp0 : x * 0x1.20dd750429b6dp0;
    }
    if (a < 1.5) {
        /* Integrate the exponential series. The recurrence avoids factorials. */
        Pair square = times(pair(x, 0), -x), p = pair(0, 0);
        for (int k = 30; k >= 1; k--) {
            p = quotient(multiply(add(p, quotient(pair(1, 0), 2 * k + 1)), square), k);
        }
        Pair result =
            multiply(times(add(p, pair(1, 0)), x), pair(0x1.20dd750429b6dp0, 0x1.1ae3a914fed8p-56));
        return complement ? add(pair(1, 0), times(result, -1)).h : result.h;
    }
    if (isinf(a)) {
        return complement ? (x < 0 ? 2 : 0) : copysign(1, x);
    }
    if (a > 6 && (!complement || x < 0)) {
        return complement ? 2 : copysign(1, x);
    }
    if (a > 28) {
        return scalbn(1, -1100);
    }
    /* Laplace's continued fraction for exp(x*x) erfc(x). */
    double p = 0;
    for (int k = 120; k; k--) {
        p = (0.5 * k) / (a + p);
    }
    double scale = 0x1.20dd750429b6dp-1 / (a + p);
    double tail = __dc_exp(times(pair(a, 0), -a)) * scale;
    if (tail < DBL_MIN) {
        errno = ERANGE;
    }
    return complement ? (x < 0 ? 2 - tail : tail) : copysign(1 - tail, x);
}
double erf(double x) {
    return error_function(x, 0);
}
double erfc(double x) {
    return error_function(x, 1);
}
static Pair positive_log_gamma(double x) {
    if (x == 1 || x == 2) {
        return pair(0, 0);
    }
    if (x < 0x1p-55) {
        return times(__dc_log(x), -1);
    }
    if (x > 0x1p1014) {
        double r = x * (log(x) - 1);
        if (isinf(r)) {
            errno = ERANGE;
        }
        return pair(r, 0);
    }
    /* Shift the argument above 16 before applying the Bernoulli expansion.
       Track the recurrence product and argument as unevaluated sums. */
    Pair prod = pair(1, 0), a = pair(x, 0);
    while (a.h < 16) {
        prod = multiply(prod, a);
        a = add(a, pair(1, 0));
    }
    Pair lx = add(__dc_log(a.h), pair(a.l / a.h, 0));
    Pair main_term = multiply(add(a, pair(-0.5, 0)), lx);
    Pair result = add(main_term, times(a, -1));
    result = add(result, pair(0x1.d67f1c864beb5p-1, -0x1.65b5a1b7ff5dfp-55));
    static const double c[] = {1.0 / 12,   -1.0 / 360,      1.0 / 1260, -1.0 / 1680,
                               1.0 / 1188, -691.0 / 360360, 1.0 / 156,  -3617.0 / 122400};
    double inv = 1 / a.h, square = inv * inv, tail = c[7];
    for (int i = 6; i >= 0; i--) {
        tail = fma(tail, square, c[i]);
    }
    result = add(result, pair(tail * inv, 0));
    if (prod.h != 1) {
        result = add(result, times(add(__dc_log(prod.h), pair(prod.l / prod.h, 0)), -1));
    }
    return result;
}
static Pair gamma_log(double x, int *neg) {
    if (x > 0) {
        return positive_log_gamma(x);
    }
    int q;
    double f = remquo(x, 1, &q);
    *neg = signbit(f) ^ ((q & 1) != 0);
    if (fabs(x) < 0x1p-55) {
        return times(__dc_log(-x), -1);
    }
    double s = sin(fma(PI, f, PI_TAIL * f));
    Pair reflection = add(__dc_log(PI), pair(PI_TAIL / PI, 0));
    reflection = add(reflection, times(__dc_log(fabs(s)), -1));
    return add(reflection, times(positive_log_gamma(1 - x), -1));
}
double lgamma(double x) {
    if (isnan(x)) {
        return x;
    }
    if (isinf(x)) {
        return HUGE_VAL;
    }
    if (x <= 0 && trunc(x) == x) {
        return __dc_pole(1);
    }
    int neg = 0;
    return gamma_log(x, &neg).h;
}
double tgamma(double x) {
    if (isnan(x) || x == HUGE_VAL) {
        return x;
    }
    if (!x) {
        return __dc_pole(x);
    }
    if (x < 0 && trunc(x) == x) {
        return __dc_domain();
    }
    if (x > 172) {
        return scalbn(1, 1100);
    }
    if (x > 0 && x <= 23 && trunc(x) == x) {
        double v = 1;
        while (--x > 1) {
            v *= x;
        }
        return v;
    }
    int neg = 0;
    Pair z = gamma_log(x, &neg);
    double result = __dc_exp(z);
    return neg ? -result : result;
}
