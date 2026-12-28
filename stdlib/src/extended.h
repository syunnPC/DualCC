/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DC_EXTENDED_H
#define DC_EXTENDED_H
#include "fp.h"
#define PI 0x1.921fb54442d18p1
#define PI_TAIL 0x1.1a62633145c07p-53
#define LN2 0x1.62e42fefa39efp-1
#define LN2_TAIL 0x1.abc9e3b39803fp-56
typedef struct {
    double h, l;
} Pair;
static inline Pair pair(double x, double y) {
    Pair r = {x, y};
    return r;
}
static inline Pair sum(double x, double y) {
    double s = x + y, b = s - x;
    return pair(s, (x - (s - b)) + (y - b));
}
static inline Pair add(Pair a, Pair b) {
    Pair s = sum(a.h, b.h);
    return sum(s.h, s.l + (a.l + b.l));
}
static inline Pair times(Pair a, double b) {
    double p = a.h * b;
    return sum(p, fma(a.h, b, -p) + a.l * b);
}
static inline Pair multiply(Pair a, Pair b) {
    Pair p = times(a, b.h);
    return sum(p.h, p.l + a.h * b.l);
}
static inline Pair quotient(Pair a, double b) {
    double q = a.h / b;
    return sum(q, (fma(-q, b, a.h) + a.l) / b);
}
Pair __dc_log(double);
double __dc_exp(Pair);
#endif
