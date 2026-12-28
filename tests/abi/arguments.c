/* SPDX-License-Identifier: Apache-2.0 */
typedef struct {
    long a, b, c;
} Big;
typedef struct {
    double a;
    long b;
} Mix;
typedef struct {
    float a, b, c, d;
} Four;
typedef struct {
    unsigned char *stack, *gp_end, *fp_end;
    int gp, fp;
} List[1];
static Big big(Big a, int b, int c, int d, int e, int f, int g, int h, int i, int j) {
    a.b += b + c + d + e + f + g + h + i + j;
    return a;
}
static Mix mixed(Mix a) {
    a.b++;
    return a;
}
static Four four(Four a) {
    a.b = a.d;
    return a;
}
static int sum(int n, ...) {
    List a, b;
    __dualcc_va_start(a, n);
    long s = 0;
    for (int j = 0; j < 10; j++)
        s += __dualcc_va_arg(a, int);
    __dualcc_va_copy(b, a);
    union {
        double d;
        unsigned long bits;
    } u;
    for (int j = 0; j < 10; j++) {
        u.d = __dualcc_va_arg(a, double);
        if (u.bits != 0x3ff0000000000000ul)
            return 11;
    }
    u.d = __dualcc_va_arg(b, double);
    if (u.bits != 0x3ff0000000000000ul)
        return 12;
    Big z = __dualcc_va_arg(a, Big);
    Mix m = __dualcc_va_arg(a, Mix);
    __dualcc_va_end(a);
    __dualcc_va_end(b);
    return s != 55 || z.c != 3 || m.b != 7 ? 13 : 0;
}
int main(void) {
    Big a = {1, 2, 3};
    Big z = big(a, 1, 2, 3, 4, 5, 6, 7, 8, 9);
    if (a.b != 2 || z.b != 47 || z.c != 3)
        return 1;
    Mix m = mixed((Mix){1.0, 6});
    if (m.b != 7)
        return 2;
    Four q = four((Four){1.f, 2.f, 3.f, 4.f});
    union {
        float f;
        unsigned bits;
    } u = {q.b};
    if (u.bits != 0x40800000)
        return 3;
    return sum(1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1., 1., 1., 1., 1., 1., 1., 1., 1., 1., a, m);
}
