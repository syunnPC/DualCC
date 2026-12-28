/* SPDX-License-Identifier: Apache-2.0 */
#include "extended.h"
/* floor(2^1280 * 2/pi), least significant word first. The product
   retains at least 256 fractional bits at the maximum finite exponent. */
static const unsigned reciprocal[] = {
    0x9af4361dU, 0xf0cfbc20U, 0xfc7b6babU, 0x56033046U, 0x1f8d5d08U, 0x6bfb5fb1U, 0x8a5292eaU,
    0x3d0739f7U, 0xebe5f17bU, 0x7527bac7U, 0x9e5fea2dU, 0x4f463f66U, 0x27cb09b7U, 0x6d367ecfU,
    0x5a0a6d1fU, 0xef2f118bU, 0xde05980fU, 0x1ff897ffU, 0xbdf9283bU, 0x9c845f8bU, 0x835339f4U,
    0x3991d639U, 0xb45f7e41U, 0xe99c7026U, 0x2ebb4484U, 0xe88235f5U, 0xb129a73eU, 0xfe1deb1cU,
    0x9d1921cU,  0x6492eeaU,  0x424dd2e0U, 0xb7246e3aU, 0xdebbc561U, 0xfe5163abU, 0x3c439041U,
    0xdb629599U, 0xf534ddc0U, 0xfc2757d1U, 0x4e441529U, 0xa2f9836eU};
static unsigned bit(const unsigned *v, int i) {
    return v[i / 32] >> (i % 32) & 1;
}
static Pair reduce(double x, int *quadrant) {
    if (x <= PI / 4) {
        *quadrant = 0;
        return pair(x, 0);
    }
    unsigned v[42] = {0};
    unsigned long m = (bits(x) & 0xfffffffffffffUL) | (1UL << 52);
    int point = 1280 + 52 - ilogb(x);
    for (int j = 0; j < 2; j++) {
        unsigned long carry = 0;
        for (int i = 0; i < 40; i++) {
            carry += (unsigned long)reciprocal[i] * (unsigned)m + v[i + j];
            v[i + j] = (unsigned)carry;
            carry >>= 32;
        }
        v[40 + j] = (unsigned)carry;
        m >>= 32;
    }
    int up = bit(v, point - 1);
    *quadrant = (int)((bit(v, point) + 2 * bit(v, point + 1) + up) & 3);
    if (up) {
        unsigned long carry = 1;
        for (int j = 0; j < 42; j++) {
            carry += ~v[j];
            v[j] = (unsigned)carry;
            carry >>= 32;
        }
    }
    int k = point - 1;
    while (k > 108 && !bit(v, k)) {
        k--;
    }
    unsigned long hi = 0, lo = 0;
    for (int i = 0; i < 53; i++) {
        hi = 2 * hi + bit(v, k - i);
        lo = 2 * lo + bit(v, k - i - 53);
    }
    Pair f = pair(scalbn((double)hi, k - point - 52), scalbn((double)lo, k - point - 105));
    return multiply(f, pair(up ? -PI / 2 : PI / 2, up ? -PI_TAIL / 2 : PI_TAIL / 2));
}
static double kernel(Pair r, int cosine) {
    double x = r.h, v = x * x;
    if (cosine) {
        double p = 1.0 / 306.0;
        for (int i = 16; i >= 2; i -= 2) {
            p = (1 - v * p) / (i * (i - 1));
        }
        return fma(-v, p, 1) - x * r.l;
    }
    double p = 1.0 / 342.0;
    for (int i = 17; i >= 3; i -= 2) {
        p = (1 - v * p) / (i * (i - 1));
    }
    return fma(-x * v, p, x) + r.l * (1 - 0.5 * v);
}
static double trig(double x, int op) {
    if (isnan(x)) {
        return x;
    }
    if (isinf(x)) {
        return __dc_domain();
    }
    if (fabs(x) < 0x1p-27) {
        return op == 1 ? 1 : x;
    }
    int q;
    Pair r = reduce(fabs(x), &q);
    double s = kernel(r, q & 1);
    if (q & 2) {
        s = -s;
    }
    if (signbit(x)) {
        s = -s;
    }
    if (!op) {
        return s;
    }
    double c = kernel(r, !(q & 1));
    if ((q + 1) & 2) {
        c = -c;
    }
    return op == 1 ? c : s / c;
}
double sin(double x) {
    return trig(x, 0);
}
double cos(double x) {
    return trig(x, 1);
}
double tan(double x) {
    return trig(x, 2);
}
double atan(double x) {
    if (isnan(x) || !x) {
        return x;
    }
    double a = fabs(x);
    if (a > 0x1p55) {
        return copysign(PI / 2, x);
    }
    int inv = a > 1;
    if (inv) {
        a = 1 / a;
    }
    int offset = a > 0.414213562373095;
    if (offset) {
        a = (a - 1) / (a + 1);
    }
    double z = a * a, p = 0;
    for (int k = 45; k >= 3; k -= 2) {
        p = fma(-z, p, 1.0 / k);
    }
    double r = fma(-a * z, p, a);
    if (offset) {
        r += PI / 4;
    }
    if (inv) {
        r = PI / 2 - r + PI_TAIL / 2;
    }
    return copysign(r, x);
}
double atan2(double y, double x) {
    if (isnan(x) || isnan(y)) {
        return x + y;
    }
    if (!y) {
        return signbit(x) ? copysign(PI, y) : y;
    }
    if (!x || isinf(y)) {
        return copysign(isinf(x) ? (x < 0 ? 3 * PI / 4 : PI / 4) : PI / 2, y);
    }
    if (isinf(x)) {
        return copysign(x < 0 ? PI : 0, y);
    }
    double a = fabs(x), b = fabs(y);
    double z = b > a ? PI / 2 - atan(a / b) + PI_TAIL / 2 : atan(b / a);
    if (x < 0) {
        z = PI - z + PI_TAIL;
    }
    return copysign(z, y);
}
double asin(double x) {
    if (isnan(x)) {
        return x;
    }
    if (fabs(x) > 1) {
        return __dc_domain();
    }
    return atan2(x, sqrt(fma(-x, x, 1)));
}
double acos(double x) {
    if (isnan(x)) {
        return x;
    }
    if (fabs(x) > 1) {
        return __dc_domain();
    }
    return atan2(sqrt(fma(-x, x, 1)), x);
}
