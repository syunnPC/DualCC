/* SPDX-License-Identifier: Apache-2.0 */
typedef unsigned long U;
typedef union {
    double d;
    U bits;
} D;
typedef union {
    float f;
    unsigned bits;
} F;
static U bits(double x) {
    D d = {x};
    return d.bits;
}
static unsigned small(float x) {
    F f = {x};
    return f.bits;
}
static double raw(U v) {
    D d = {.bits = v};
    return d.d;
}
static float raw32(unsigned v) {
    F f = {.bits = v};
    return f.f;
}
#define flags() __dualcc_fenv(1, 0)
#define clear() __dualcc_fenv(3, 0)
int main(void) {
    double a = 1.0, b = 10.0;
    for (int mode = 0; mode < 4; mode++) {
        __dualcc_fenv(2, mode);
        clear();
        if (__dualcc_fenv(0, 0) != mode)
            return 1;
        if (bits(a / b) != 0x3fb9999999999999ul + (mode == 0 || mode == 2))
            return 2;
        if (flags() != 16)
            return 3;
        if (bits(-a / b) != 0xbfb9999999999999ul + (mode == 0 || mode == 1))
            return 4;
        if (bits(a - a) != (mode == 1 ? 1ul << 63 : 0))
            return 5;
        if (small(1.f / 10.f) != 0x3dccccccl + (mode == 0 || mode == 2))
            return 6;
    }
    __dualcc_fenv(2, 0);
    clear();
    double zero = 0., inf = 1. / zero;
    if (bits(inf) != 0x7ff0000000000000ul || flags() != 2)
        return 7;
    double nan = inf - inf;
    if (bits(nan) != 0x7ff8000000000000ul || flags() != 3)
        return 8;
    clear();
    if (nan == nan || !(nan != zero) || flags())
        return 9;
    if (nan < zero || nan >= zero || flags() != 1)
        return 10;
    if (-zero != zero || bits(-zero) != 1ul << 63)
        return 11;
    clear();
    double tiny = raw(1);
    if (bits(tiny + tiny) != 2 || flags())
        return 12;
    if (bits(tiny / 2.) || flags() != 24)
        return 13;
    clear();
    double max = raw(0x7feffffffffffffful);
    if (bits(max * 2.) != bits(inf) || flags() != 20)
        return 14;
    clear();
    U x = (1ul << 63) + (1ul << 39) + 1;
    if (small((float)x) != 0x5f000001u)
        return 15;
    if ((U)(float)x != (1ul << 63) + (1ul << 40))
        return 16;
    if ((long)(double)-1234567890123L != -1234567890123L)
        return 17;
    if ((int)-5.75 != -5 || (unsigned)4294967295. != 4294967295u)
        return 18;
    long double ld = 1.25L;
    if (ld * 4.L != 5.L || ld + 1.L != 2.25L)
        return 19;
    if (small((float)(double)raw32(1)) != 1)
        return 20;
    if (small((float)raw(0x3ff0000010000001ul)) != 0x3f800001u)
        return 21;
    if ((int)(float)-13 != -13 || (unsigned)(float)123u != 123u)
        return 22;
    if (small((1.f + 2.f) * 3.f - 1.f) != 0x41000000u)
        return 23;
    clear();
    if (raw(0x7ff0000000000001ul) == a || flags() != 1)
        return 24;
    if (!(a < b && b > a && a <= a && a >= a && -b < -a))
        return 25;
    return 0;
}
