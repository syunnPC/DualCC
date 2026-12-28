/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <math.h>
#include <float.h>
#include <fenv.h>
#include <errno.h>
#include <string.h>
#include <stdint.h>
static int close_to(double x, double ref, double eps) {
    return x == ref || fabs(x - ref) <= fabs(ref) * eps * 2;
}
static void test_DBL(void) {
    int power = 0, quotient = 0;
    double whole = 0;
    CHECK(close_to(acos(0.5), 1.0471975511965977, DBL_EPSILON));
    CHECK(close_to(asin(0.5), 0.5235987755982989, DBL_EPSILON));
    CHECK(close_to(atan(1), 0.7853981633974483, DBL_EPSILON));
    CHECK(close_to(atan2(1, -1), 2.356194490192345, DBL_EPSILON));
    CHECK(close_to(cos(1), 0.5403023058681398, DBL_EPSILON));
    CHECK(close_to(sin(1), 0.8414709848078965, DBL_EPSILON));
    CHECK(close_to(tan(1), 1.5574077246549023, DBL_EPSILON));
    CHECK(close_to(acosh(2), 1.3169578969248167, DBL_EPSILON));
    CHECK(close_to(asinh(1), 0.881373587019543, DBL_EPSILON));
    CHECK(close_to(atanh(0.5), 0.5493061443340548, DBL_EPSILON));
    CHECK(close_to(cosh(1), 1.5430806348152437, DBL_EPSILON));
    CHECK(close_to(sinh(1), 1.1752011936438014, DBL_EPSILON));
    CHECK(close_to(tanh(1), 0.7615941559557649, DBL_EPSILON));
    CHECK(close_to(exp(1), 2.718281828459045, DBL_EPSILON));
    CHECK(close_to(exp2(5), 32, DBL_EPSILON));
    CHECK(close_to(expm1(1), 1.718281828459045, DBL_EPSILON));
    CHECK(close_to(frexp(8, &power), 0.5, DBL_EPSILON));
    CHECK(close_to(ilogb(16), 4, DBL_EPSILON));
    CHECK(close_to(ldexp(0.5, 3), 4, DBL_EPSILON));
    CHECK(close_to(log(2), 0.6931471805599453, DBL_EPSILON));
    CHECK(close_to(log10(100), 2, DBL_EPSILON));
    CHECK(close_to(log1p(0.5), 0.4054651081081644, DBL_EPSILON));
    CHECK(close_to(log2(8), 3, DBL_EPSILON));
    CHECK(close_to(logb(8), 3, DBL_EPSILON));
    CHECK(close_to(modf(3.25, &whole), 0.25, DBL_EPSILON));
    CHECK(close_to(scalbn(1, -1), 0.5, DBL_EPSILON));
    CHECK(close_to(scalbln(2, 4L), 32, DBL_EPSILON));
    CHECK(close_to(cbrt(-27), -3, DBL_EPSILON));
    CHECK(close_to(fabs(-1), 1, DBL_EPSILON));
    CHECK(close_to(hypot(3, 4), 5, DBL_EPSILON));
    CHECK(close_to(pow(2, 3), 8, DBL_EPSILON));
    CHECK(close_to(sqrt(2), 1.4142135623730951, DBL_EPSILON));
    CHECK(close_to(erf(1), 0.8427007929497149, DBL_EPSILON));
    CHECK(close_to(erfc(2), 0.004677734981047266, DBL_EPSILON));
    CHECK(close_to(lgamma(0.5), 0.5723649429247001, DBL_EPSILON));
    CHECK(close_to(tgamma(5), 24, DBL_EPSILON));
    CHECK(close_to(ceil(-0.5), 0, DBL_EPSILON));
    CHECK(close_to(floor(-0.5), -1, DBL_EPSILON));
    CHECK(close_to(nearbyint(2.5), 2, DBL_EPSILON));
    CHECK(close_to(rint(3.5), 4, DBL_EPSILON));
    CHECK(close_to(lrint(2.5), 2, DBL_EPSILON));
    CHECK(close_to(llrint(-2.5), -2, DBL_EPSILON));
    CHECK(close_to(round(-2.5), -3, DBL_EPSILON));
    CHECK(close_to(lround(2.5), 3, DBL_EPSILON));
    CHECK(close_to(llround(4.5), 5, DBL_EPSILON));
    CHECK(close_to(trunc(-3.5), -3, DBL_EPSILON));
    CHECK(close_to(fmod(7, 4), 3, DBL_EPSILON));
    CHECK(close_to(remainder(7, 4), -1, DBL_EPSILON));
    CHECK(close_to(remquo(7, 4, &quotient), -1, DBL_EPSILON));
    CHECK(close_to(copysign(1, -0.0), -1, DBL_EPSILON));
    CHECK(close_to(fdim(1, 3), 0, DBL_EPSILON));
    CHECK(close_to(fmax(-1, 1), 1, DBL_EPSILON));
    CHECK(close_to(fmin(-1, 1), -1, DBL_EPSILON));
    CHECK(close_to(fma(2, 3, 1), 7, DBL_EPSILON));
    CHECK(isnan(nan("7")));
    CHECK(nextafter(1, 2) == 1 + DBL_EPSILON);
    CHECK(nexttoward(0, 1) == DBL_TRUE_MIN);
    CHECK(power == 4 && whole == 3 && quotient == 2);
}
static void test_LDBL(void) {
    int power = 0, quotient = 0;
    long double whole = 0;
    CHECK(close_to(acosl(0.5), 1.0471975511965977, LDBL_EPSILON));
    CHECK(close_to(asinl(0.5), 0.5235987755982989, LDBL_EPSILON));
    CHECK(close_to(atanl(1), 0.7853981633974483, LDBL_EPSILON));
    CHECK(close_to(atan2l(1, -1), 2.356194490192345, LDBL_EPSILON));
    CHECK(close_to(cosl(1), 0.5403023058681398, LDBL_EPSILON));
    CHECK(close_to(sinl(1), 0.8414709848078965, LDBL_EPSILON));
    CHECK(close_to(tanl(1), 1.5574077246549023, LDBL_EPSILON));
    CHECK(close_to(acoshl(2), 1.3169578969248167, LDBL_EPSILON));
    CHECK(close_to(asinhl(1), 0.881373587019543, LDBL_EPSILON));
    CHECK(close_to(atanhl(0.5), 0.5493061443340548, LDBL_EPSILON));
    CHECK(close_to(coshl(1), 1.5430806348152437, LDBL_EPSILON));
    CHECK(close_to(sinhl(1), 1.1752011936438014, LDBL_EPSILON));
    CHECK(close_to(tanhl(1), 0.7615941559557649, LDBL_EPSILON));
    CHECK(close_to(expl(1), 2.718281828459045, LDBL_EPSILON));
    CHECK(close_to(exp2l(5), 32, LDBL_EPSILON));
    CHECK(close_to(expm1l(1), 1.718281828459045, LDBL_EPSILON));
    CHECK(close_to(frexpl(8, &power), 0.5, LDBL_EPSILON));
    CHECK(close_to(ilogbl(16), 4, LDBL_EPSILON));
    CHECK(close_to(ldexpl(0.5, 3), 4, LDBL_EPSILON));
    CHECK(close_to(logl(2), 0.6931471805599453, LDBL_EPSILON));
    CHECK(close_to(log10l(100), 2, LDBL_EPSILON));
    CHECK(close_to(log1pl(0.5), 0.4054651081081644, LDBL_EPSILON));
    CHECK(close_to(log2l(8), 3, LDBL_EPSILON));
    CHECK(close_to(logbl(8), 3, LDBL_EPSILON));
    CHECK(close_to(modfl(3.25, &whole), 0.25, LDBL_EPSILON));
    CHECK(close_to(scalbnl(1, -1), 0.5, LDBL_EPSILON));
    CHECK(close_to(scalblnl(2, 4L), 32, LDBL_EPSILON));
    CHECK(close_to(cbrtl(-27), -3, LDBL_EPSILON));
    CHECK(close_to(fabsl(-1), 1, LDBL_EPSILON));
    CHECK(close_to(hypotl(3, 4), 5, LDBL_EPSILON));
    CHECK(close_to(powl(2, 3), 8, LDBL_EPSILON));
    CHECK(close_to(sqrtl(2), 1.4142135623730951, LDBL_EPSILON));
    CHECK(close_to(erfl(1), 0.8427007929497149, LDBL_EPSILON));
    CHECK(close_to(erfcl(2), 0.004677734981047266, LDBL_EPSILON));
    CHECK(close_to(lgammal(0.5), 0.5723649429247001, LDBL_EPSILON));
    CHECK(close_to(tgammal(5), 24, LDBL_EPSILON));
    CHECK(close_to(ceill(-0.5), 0, LDBL_EPSILON));
    CHECK(close_to(floorl(-0.5), -1, LDBL_EPSILON));
    CHECK(close_to(nearbyintl(2.5), 2, LDBL_EPSILON));
    CHECK(close_to(rintl(3.5), 4, LDBL_EPSILON));
    CHECK(close_to(lrintl(2.5), 2, LDBL_EPSILON));
    CHECK(close_to(llrintl(-2.5), -2, LDBL_EPSILON));
    CHECK(close_to(roundl(-2.5), -3, LDBL_EPSILON));
    CHECK(close_to(lroundl(2.5), 3, LDBL_EPSILON));
    CHECK(close_to(llroundl(4.5), 5, LDBL_EPSILON));
    CHECK(close_to(truncl(-3.5), -3, LDBL_EPSILON));
    CHECK(close_to(fmodl(7, 4), 3, LDBL_EPSILON));
    CHECK(close_to(remainderl(7, 4), -1, LDBL_EPSILON));
    CHECK(close_to(remquol(7, 4, &quotient), -1, LDBL_EPSILON));
    CHECK(close_to(copysignl(1, -0.0), -1, LDBL_EPSILON));
    CHECK(close_to(fdiml(1, 3), 0, LDBL_EPSILON));
    CHECK(close_to(fmaxl(-1, 1), 1, LDBL_EPSILON));
    CHECK(close_to(fminl(-1, 1), -1, LDBL_EPSILON));
    CHECK(close_to(fmal(2, 3, 1), 7, LDBL_EPSILON));
    CHECK(isnan(nanl("7")));
    CHECK(nextafterl(1, 2) == 1 + LDBL_EPSILON);
    CHECK(nexttowardl(0, 1) == LDBL_TRUE_MIN);
    CHECK(power == 4 && whole == 3 && quotient == 2);
}
static void test_FLT(void) {
    int power = 0, quotient = 0;
    float whole = 0;
    CHECK(close_to(acosf(0.5), 1.0471975511965977, FLT_EPSILON));
    CHECK(close_to(asinf(0.5), 0.5235987755982989, FLT_EPSILON));
    CHECK(close_to(atanf(1), 0.7853981633974483, FLT_EPSILON));
    CHECK(close_to(atan2f(1, -1), 2.356194490192345, FLT_EPSILON));
    CHECK(close_to(cosf(1), 0.5403023058681398, FLT_EPSILON));
    CHECK(close_to(sinf(1), 0.8414709848078965, FLT_EPSILON));
    CHECK(close_to(tanf(1), 1.5574077246549023, FLT_EPSILON));
    CHECK(close_to(acoshf(2), 1.3169578969248167, FLT_EPSILON));
    CHECK(close_to(asinhf(1), 0.881373587019543, FLT_EPSILON));
    CHECK(close_to(atanhf(0.5), 0.5493061443340548, FLT_EPSILON));
    CHECK(close_to(coshf(1), 1.5430806348152437, FLT_EPSILON));
    CHECK(close_to(sinhf(1), 1.1752011936438014, FLT_EPSILON));
    CHECK(close_to(tanhf(1), 0.7615941559557649, FLT_EPSILON));
    CHECK(close_to(expf(1), 2.718281828459045, FLT_EPSILON));
    CHECK(close_to(exp2f(5), 32, FLT_EPSILON));
    CHECK(close_to(expm1f(1), 1.718281828459045, FLT_EPSILON));
    CHECK(close_to(frexpf(8, &power), 0.5, FLT_EPSILON));
    CHECK(close_to(ilogbf(16), 4, FLT_EPSILON));
    CHECK(close_to(ldexpf(0.5, 3), 4, FLT_EPSILON));
    CHECK(close_to(logf(2), 0.6931471805599453, FLT_EPSILON));
    CHECK(close_to(log10f(100), 2, FLT_EPSILON));
    CHECK(close_to(log1pf(0.5), 0.4054651081081644, FLT_EPSILON));
    CHECK(close_to(log2f(8), 3, FLT_EPSILON));
    CHECK(close_to(logbf(8), 3, FLT_EPSILON));
    CHECK(close_to(modff(3.25, &whole), 0.25, FLT_EPSILON));
    CHECK(close_to(scalbnf(1, -1), 0.5, FLT_EPSILON));
    CHECK(close_to(scalblnf(2, 4L), 32, FLT_EPSILON));
    CHECK(close_to(cbrtf(-27), -3, FLT_EPSILON));
    CHECK(close_to(fabsf(-1), 1, FLT_EPSILON));
    CHECK(close_to(hypotf(3, 4), 5, FLT_EPSILON));
    CHECK(close_to(powf(2, 3), 8, FLT_EPSILON));
    CHECK(close_to(sqrtf(2), 1.4142135623730951, FLT_EPSILON));
    CHECK(close_to(erff(1), 0.8427007929497149, FLT_EPSILON));
    CHECK(close_to(erfcf(2), 0.004677734981047266, FLT_EPSILON));
    CHECK(close_to(lgammaf(0.5), 0.5723649429247001, FLT_EPSILON));
    CHECK(close_to(tgammaf(5), 24, FLT_EPSILON));
    CHECK(close_to(ceilf(-0.5), 0, FLT_EPSILON));
    CHECK(close_to(floorf(-0.5), -1, FLT_EPSILON));
    CHECK(close_to(nearbyintf(2.5), 2, FLT_EPSILON));
    CHECK(close_to(rintf(3.5), 4, FLT_EPSILON));
    CHECK(close_to(lrintf(2.5), 2, FLT_EPSILON));
    CHECK(close_to(llrintf(-2.5), -2, FLT_EPSILON));
    CHECK(close_to(roundf(-2.5), -3, FLT_EPSILON));
    CHECK(close_to(lroundf(2.5), 3, FLT_EPSILON));
    CHECK(close_to(llroundf(4.5), 5, FLT_EPSILON));
    CHECK(close_to(truncf(-3.5), -3, FLT_EPSILON));
    CHECK(close_to(fmodf(7, 4), 3, FLT_EPSILON));
    CHECK(close_to(remainderf(7, 4), -1, FLT_EPSILON));
    CHECK(close_to(remquof(7, 4, &quotient), -1, FLT_EPSILON));
    CHECK(close_to(copysignf(1, -0.0), -1, FLT_EPSILON));
    CHECK(close_to(fdimf(1, 3), 0, FLT_EPSILON));
    CHECK(close_to(fmaxf(-1, 1), 1, FLT_EPSILON));
    CHECK(close_to(fminf(-1, 1), -1, FLT_EPSILON));
    CHECK(close_to(fmaf(2, 3, 1), 7, FLT_EPSILON));
    CHECK(isnan(nanf("7")));
    CHECK(nextafterf(1, 2) == 1 + FLT_EPSILON);
    CHECK(nexttowardf(0, 1) == FLT_TRUE_MIN);
    CHECK(power == 4 && whole == 3 && quotient == 2);
}
static const double special[] = {INFINITY, -INFINITY, NAN};
int main(void) {
    CHECK(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 && LDBL_MANT_DIG == 53 &&
          DECIMAL_DIG == 17);
    CHECK(isinf(special[0]) && signbit(special[1]) && isnan(special[2]));
    CHECK(fpclassify(FLT_TRUE_MIN) == FP_SUBNORMAL && fpclassify(-0.0) == FP_ZERO &&
          isnormal(DBL_MIN));
    CHECK(signbit(sqrt(-0.0)) && signbit(sin(-0.0)) && signbit(fmin(0.0, -0.0)));
    CHECK(fma(0x1.0000000000001p0, 0x1.ffffffffffffep-1, -1) == -0x1p-104);
    CHECK(fmaf(0x1.000002p0f, 0x1.fffffcp-1f, -1) == -0x1p-46f);
    CHECK(fmal(DBL_MAX, 2, -DBL_MAX) == DBL_MAX);
    CHECK(close_to(sin(1e300), -0.8178819121159085, DBL_EPSILON));
    CHECK(close_to(cos(1e30), -0.9999564608959665, DBL_EPSILON));
    test_DBL();
    test_LDBL();
    test_FLT();
    fenv_t env;
    fexcept_t flags;
    CHECK(!fesetenv(FE_DFL_ENV) && !fegetenv(&env) && !fetestexcept(FE_ALL_EXCEPT));
    CHECK(!feraiseexcept(FE_DIVBYZERO) && !fegetexceptflag(&flags, FE_ALL_EXCEPT) &&
          flags == FE_DIVBYZERO);
    CHECK(!feholdexcept(&env) && !fetestexcept(FE_ALL_EXCEPT));
    CHECK(!feraiseexcept(FE_INVALID) && !feupdateenv(&env) &&
          fetestexcept(FE_ALL_EXCEPT) == (FE_INVALID | FE_DIVBYZERO));
    CHECK(!fesetexceptflag(&flags, FE_ALL_EXCEPT) && !feclearexcept(FE_ALL_EXCEPT));
    CHECK(isunordered(NAN, 1.0) && !fetestexcept(FE_INVALID));
    CHECK(isunordered(special[2], 0) && !isgreater(special[2], 1) && !islessequal(special[2], 3) &&
          !fetestexcept(FE_INVALID));
    CHECK(isless(1, 2) && islessgreater(1, 2) && isgreaterequal(2, 2));
    uint64_t snan64 = UINT64_C(0x7ff0000000000001);
    uint32_t snan32 = UINT32_C(0xff800001);
    double sn;
    float snf;
    memcpy(&sn, &snan64, sizeof sn);
    memcpy(&snf, &snan32, sizeof snf);
    CHECK(isnan(sqrt(sn)) && fetestexcept(FE_ALL_EXCEPT) == FE_INVALID);
    CHECK(!feclearexcept(FE_ALL_EXCEPT));
    CHECK(isnan(sqrtf(snf)) && fetestexcept(FE_ALL_EXCEPT) == FE_INVALID);
    CHECK(!feclearexcept(FE_ALL_EXCEPT));
    int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO}, rounds[] = {1, 3, 2, 0};
    for (int i = 0; i < 4; i++) {
        CHECK(!fesetround(modes[i]) && fegetround() == modes[i] && FLT_ROUNDS == rounds[i]);
        int quo;
        CHECK(remainder(1, 0x1p200) == 1);
        CHECK(remquo(0x1.0000000000001p-2, 1, &quo) == 0x1.0000000000001p-2 && quo == 0);
        CHECK(remainder(0x1.ffffffffffffep1023, DBL_MAX) == -0x1p971);
        CHECK(remquo(-7, 2, &quo) == 1 && quo == -4);
        CHECK(!fetestexcept(FE_ALL_EXCEPT));
        CHECK(nearbyint(1.5) == (i == 0 || i == 2 ? 2 : 1));
    }
    CHECK(!fesetenv(FE_DFL_ENV));
    errno = 0;
    CHECK(isnan(sqrt(-1)) && errno == EDOM && fetestexcept(FE_INVALID));
    errno = 0;
    CHECK(isinf(log(0)) && errno == ERANGE && fetestexcept(FE_DIVBYZERO));
    errno = 0;
    CHECK(isinf(exp(1000)) && errno == ERANGE && fetestexcept(FE_OVERFLOW));
    errno = 0;
    CHECK(exp(-1000) == 0 && errno == ERANGE && fetestexcept(FE_UNDERFLOW));
    unsigned long state = 1;
    for (int i = 0; i < 32; i++) {
        state = state * 6364136223846793005UL + 1;
        double x;
        memcpy(&x, &state, 8);
        if (isfinite(x)) {
            char text[48];
            snprintf(text, sizeof text, "%.17g", x);
            double y = strtod(text, NULL);
            CHECK(!memcmp(&x, &y, 8));
        }
    }
    return 0;
}
