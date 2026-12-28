/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_MATH_H
#define _DUALCC_MATH_H
typedef float float_t;
typedef double double_t;
#ifdef __DC_ANALYSIS
#define HUGE_VAL __builtin_huge_val()
#define HUGE_VALF __builtin_huge_valf()
#define HUGE_VALL __builtin_huge_vall()
#else
#define HUGE_VAL 0x1p1024
#define HUGE_VALF 0x1p128f
#define HUGE_VALL 0x1p1024L
#endif
#define INFINITY HUGE_VALF
#define NAN (0.0f / 0.0f)
#define FP_INFINITE 1
#define FP_NAN 0
#define FP_NORMAL 2
#define FP_SUBNORMAL 3
#define FP_ZERO 4
#define FP_ILOGB0 (-2147483647 - 1)
#define FP_ILOGBNAN 2147483647
#define MATH_ERRNO 1
#define MATH_ERREXCEPT 2
#define math_errhandling (MATH_ERRNO | MATH_ERREXCEPT)
int __dc_class(double);
int __dc_classf(float);
int __dc_sign(double);
int __dc_signf(float);
int __dc_cmp(double, double);
#define fpclassify(x) _Generic((x), float: __dc_classf, default: __dc_class)(x)
#define signbit(x) _Generic((x), float: __dc_signf, default: __dc_sign)(x)
#define isfinite(x) (fpclassify(x) >= FP_NORMAL)
#define isnormal(x) (fpclassify(x) == FP_NORMAL)
#define isinf(x) (fpclassify(x) == FP_INFINITE)
#define isnan(x) (fpclassify(x) == FP_NAN)
#define isgreater(x, y) (__dc_cmp((x), (y)) == 4)
#define isgreaterequal(x, y) ((__dc_cmp((x), (y)) & 6) != 0)
#define isless(x, y) (__dc_cmp((x), (y)) == 1)
#define islessequal(x, y) ((__dc_cmp((x), (y)) & 3) != 0)
#define islessgreater(x, y) ((__dc_cmp((x), (y)) & 5) != 0)
#define isunordered(x, y) (__dc_cmp((x), (y)) == 0)
double acos(double);
long double acosl(long double);
float acosf(float);
double asin(double);
long double asinl(long double);
float asinf(float);
double atan(double);
long double atanl(long double);
float atanf(float);
double atan2(double, double);
long double atan2l(long double, long double);
float atan2f(float, float);
double cos(double);
long double cosl(long double);
float cosf(float);
double sin(double);
long double sinl(long double);
float sinf(float);
double tan(double);
long double tanl(long double);
float tanf(float);
double acosh(double);
long double acoshl(long double);
float acoshf(float);
double asinh(double);
long double asinhl(long double);
float asinhf(float);
double atanh(double);
long double atanhl(long double);
float atanhf(float);
double cosh(double);
long double coshl(long double);
float coshf(float);
double sinh(double);
long double sinhl(long double);
float sinhf(float);
double tanh(double);
long double tanhl(long double);
float tanhf(float);
double exp(double);
long double expl(long double);
float expf(float);
double exp2(double);
long double exp2l(long double);
float exp2f(float);
double expm1(double);
long double expm1l(long double);
float expm1f(float);
double frexp(double, int *);
long double frexpl(long double, int *);
float frexpf(float, int *);
int ilogb(double);
int ilogbl(long double);
int ilogbf(float);
double ldexp(double, int);
long double ldexpl(long double, int);
float ldexpf(float, int);
double log(double);
long double logl(long double);
float logf(float);
double log10(double);
long double log10l(long double);
float log10f(float);
double log1p(double);
long double log1pl(long double);
float log1pf(float);
double log2(double);
long double log2l(long double);
float log2f(float);
double logb(double);
long double logbl(long double);
float logbf(float);
double modf(double, double *);
long double modfl(long double, long double *);
float modff(float, float *);
double scalbn(double, int);
long double scalbnl(long double, int);
float scalbnf(float, int);
double scalbln(double, long);
long double scalblnl(long double, long);
float scalblnf(float, long);
double cbrt(double);
long double cbrtl(long double);
float cbrtf(float);
double fabs(double);
long double fabsl(long double);
float fabsf(float);
double hypot(double, double);
long double hypotl(long double, long double);
float hypotf(float, float);
double pow(double, double);
long double powl(long double, long double);
float powf(float, float);
double sqrt(double);
long double sqrtl(long double);
float sqrtf(float);
double erf(double);
long double erfl(long double);
float erff(float);
double erfc(double);
long double erfcl(long double);
float erfcf(float);
double lgamma(double);
long double lgammal(long double);
float lgammaf(float);
double tgamma(double);
long double tgammal(long double);
float tgammaf(float);
double ceil(double);
long double ceill(long double);
float ceilf(float);
double floor(double);
long double floorl(long double);
float floorf(float);
double nearbyint(double);
long double nearbyintl(long double);
float nearbyintf(float);
double rint(double);
long double rintl(long double);
float rintf(float);
long lrint(double);
long lrintl(long double);
long lrintf(float);
long long llrint(double);
long long llrintl(long double);
long long llrintf(float);
double round(double);
long double roundl(long double);
float roundf(float);
long lround(double);
long lroundl(long double);
long lroundf(float);
long long llround(double);
long long llroundl(long double);
long long llroundf(float);
double trunc(double);
long double truncl(long double);
float truncf(float);
double fmod(double, double);
long double fmodl(long double, long double);
float fmodf(float, float);
double remainder(double, double);
long double remainderl(long double, long double);
float remainderf(float, float);
double remquo(double, double, int *);
long double remquol(long double, long double, int *);
float remquof(float, float, int *);
double copysign(double, double);
long double copysignl(long double, long double);
float copysignf(float, float);
double nan(const char *);
long double nanl(const char *);
float nanf(const char *);
double nextafter(double, double);
long double nextafterl(long double, long double);
float nextafterf(float, float);
double nexttoward(double, long double);
long double nexttowardl(long double, long double);
float nexttowardf(float, long double);
double fdim(double, double);
long double fdiml(long double, long double);
float fdimf(float, float);
double fmax(double, double);
long double fmaxl(long double, long double);
float fmaxf(float, float);
double fmin(double, double);
long double fminl(long double, long double);
float fminf(float, float);
double fma(double, double, double);
long double fmal(long double, long double, long double);
float fmaf(float, float, float);
#endif
