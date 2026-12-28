/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DC_FP_H
#define DC_FP_H
#include "internal.h"
#include <math.h>
#include <float.h>
typedef union {
    double d;
    unsigned long u;
} Binary;
typedef union {
    float f;
    unsigned u;
} Single;
#define SIGN (1UL << 63)
#define INF_BITS 0x7ff0000000000000UL
#define QUIET_BITS 0x7ff8000000000000UL
static inline double real(unsigned long bits) {
    Binary v;
    v.u = bits;
    return v.d;
}
static inline unsigned long bits(double d) {
    Binary v;
    v.d = d;
    return v.u;
}
static inline float single(unsigned u) {
    Single v;
    v.u = u;
    return v.f;
}
static inline unsigned raw(float x) {
    Single v;
    v.f = x;
    return v.u;
}
double __dc_domain(void);
double __dc_pole(double);
unsigned long __dc_binary(const char *, int, int, int, int, int);
int __dc_decimal(char *, double, int, int, int, int, int *);
#endif
