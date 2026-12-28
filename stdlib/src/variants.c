/* SPDX-License-Identifier: Apache-2.0 */
#include "fp.h"
static float narrow(double d) {
    float x = (float)d;
    if (isfinite(d) && (isinf(x) || (fabs(d) < FLT_MIN && (double)x != d))) {
        errno = ERANGE;
    }
    return x;
}
long double acosl(long double x) {
    return acos(x);
}
float acosf(float x) {
    return narrow(acos(x));
}
long double asinl(long double x) {
    return asin(x);
}
float asinf(float x) {
    return narrow(asin(x));
}
long double atanl(long double x) {
    return atan(x);
}
float atanf(float x) {
    return narrow(atan(x));
}
long double atan2l(long double x, long double y) {
    return atan2(x, y);
}
float atan2f(float x, float y) {
    return narrow(atan2(x, y));
}
long double cosl(long double x) {
    return cos(x);
}
float cosf(float x) {
    return narrow(cos(x));
}
long double sinl(long double x) {
    return sin(x);
}
float sinf(float x) {
    return narrow(sin(x));
}
long double tanl(long double x) {
    return tan(x);
}
float tanf(float x) {
    return narrow(tan(x));
}
long double acoshl(long double x) {
    return acosh(x);
}
float acoshf(float x) {
    return narrow(acosh(x));
}
long double asinhl(long double x) {
    return asinh(x);
}
float asinhf(float x) {
    return narrow(asinh(x));
}
long double atanhl(long double x) {
    return atanh(x);
}
float atanhf(float x) {
    return narrow(atanh(x));
}
long double coshl(long double x) {
    return cosh(x);
}
float coshf(float x) {
    return narrow(cosh(x));
}
long double sinhl(long double x) {
    return sinh(x);
}
float sinhf(float x) {
    return narrow(sinh(x));
}
long double tanhl(long double x) {
    return tanh(x);
}
float tanhf(float x) {
    return narrow(tanh(x));
}
long double expl(long double x) {
    return exp(x);
}
float expf(float x) {
    return narrow(exp(x));
}
long double exp2l(long double x) {
    return exp2(x);
}
float exp2f(float x) {
    return narrow(exp2(x));
}
long double expm1l(long double x) {
    return expm1(x);
}
float expm1f(float x) {
    return narrow(expm1(x));
}
long double frexpl(long double x, int *y) {
    return frexp(x, y);
}
float frexpf(float x, int *y) {
    return frexp(x, y);
}
int ilogbl(long double x) {
    return ilogb(x);
}
int ilogbf(float x) {
    return ilogb(x);
}
long double ldexpl(long double x, int y) {
    return ldexp(x, y);
}
float ldexpf(float x, int y) {
    return narrow(ldexp(x, y));
}
long double logl(long double x) {
    return log(x);
}
float logf(float x) {
    return narrow(log(x));
}
long double log10l(long double x) {
    return log10(x);
}
float log10f(float x) {
    return narrow(log10(x));
}
long double log1pl(long double x) {
    return log1p(x);
}
float log1pf(float x) {
    return narrow(log1p(x));
}
long double log2l(long double x) {
    return log2(x);
}
float log2f(float x) {
    return narrow(log2(x));
}
long double logbl(long double x) {
    return logb(x);
}
float logbf(float x) {
    return logb(x);
}
long double scalbnl(long double x, int y) {
    return scalbn(x, y);
}
float scalbnf(float x, int y) {
    return narrow(scalbn(x, y));
}
long double scalblnl(long double x, long y) {
    return scalbln(x, y);
}
float scalblnf(float x, long y) {
    return narrow(scalbln(x, y));
}
long double cbrtl(long double x) {
    return cbrt(x);
}
float cbrtf(float x) {
    return narrow(cbrt(x));
}
long double fabsl(long double x) {
    return fabs(x);
}
float fabsf(float x) {
    return single(raw(x) & 0x7fffffff);
}
long double hypotl(long double x, long double y) {
    return hypot(x, y);
}
float hypotf(float x, float y) {
    return narrow(hypot(x, y));
}
long double powl(long double x, long double y) {
    return pow(x, y);
}
float powf(float x, float y) {
    return narrow(pow(x, y));
}
long double erfl(long double x) {
    return erf(x);
}
float erff(float x) {
    return narrow(erf(x));
}
long double erfcl(long double x) {
    return erfc(x);
}
float erfcf(float x) {
    return narrow(erfc(x));
}
long double lgammal(long double x) {
    return lgamma(x);
}
float lgammaf(float x) {
    return narrow(lgamma(x));
}
long double tgammal(long double x) {
    return tgamma(x);
}
float tgammaf(float x) {
    return narrow(tgamma(x));
}
long double ceill(long double x) {
    return ceil(x);
}
float ceilf(float x) {
    return ceil(x);
}
long double floorl(long double x) {
    return floor(x);
}
float floorf(float x) {
    return floor(x);
}
long double nearbyintl(long double x) {
    return nearbyint(x);
}
float nearbyintf(float x) {
    return nearbyint(x);
}
long double rintl(long double x) {
    return rint(x);
}
float rintf(float x) {
    return rint(x);
}
long lrintl(long double x) {
    return lrint(x);
}
long lrintf(float x) {
    return lrint(x);
}
long long llrintl(long double x) {
    return llrint(x);
}
long long llrintf(float x) {
    return llrint(x);
}
long double roundl(long double x) {
    return round(x);
}
float roundf(float x) {
    return round(x);
}
long lroundl(long double x) {
    return lround(x);
}
long lroundf(float x) {
    return lround(x);
}
long long llroundl(long double x) {
    return llround(x);
}
long long llroundf(float x) {
    return llround(x);
}
long double truncl(long double x) {
    return trunc(x);
}
float truncf(float x) {
    return trunc(x);
}
long double fmodl(long double x, long double y) {
    return fmod(x, y);
}
float fmodf(float x, float y) {
    return fmod(x, y);
}
long double remainderl(long double x, long double y) {
    return remainder(x, y);
}
float remainderf(float x, float y) {
    return remainder(x, y);
}
long double remquol(long double x, long double y, int *z) {
    return remquo(x, y, z);
}
float remquof(float x, float y, int *z) {
    return remquo(x, y, z);
}
long double copysignl(long double x, long double y) {
    return copysign(x, y);
}
float copysignf(float x, float y) {
    return single((raw(x) & 0x7fffffff) | (raw(y) & 0x80000000));
}
long double fdiml(long double x, long double y) {
    return fdim(x, y);
}
float fdimf(float x, float y) {
    return narrow(fdim(x, y));
}
long double fmaxl(long double x, long double y) {
    return fmax(x, y);
}
float fmaxf(float x, float y) {
    return fmax(x, y);
}
long double fminl(long double x, long double y) {
    return fmin(x, y);
}
float fminf(float x, float y) {
    return fmin(x, y);
}
