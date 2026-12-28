/* SPDX-License-Identifier: Apache-2.0 */
typedef struct {
    void *stack, *gp, *fp;
    int g, f;
} Cursor[1];
typedef struct {
    double a;
    long b;
} Mix;
typedef struct {
    long a, b;
} Pair;
typedef struct {
    double a, b, c;
} Three;
static int split(int n, ...) {
    Cursor c;
    __dualcc_va_start(c, n);
    for (long j = 1; j <= 6; j++) {
        if (__dualcc_va_arg(c, long) != j)
            return 1;
    }
    Pair p = __dualcc_va_arg(c, Pair);
    if (p.a != 55 || p.b != 56 || __dualcc_va_arg(c, long) != 57)
        return 2;
    __dualcc_va_end(c);
    return 0;
}
static int rollback(int n, ...) {
    Cursor c;
    __dualcc_va_start(c, n);
    for (long j = 1; j <= 5; j++) {
        if (__dualcc_va_arg(c, long) != j)
            return 3;
    }
    Mix m = __dualcc_va_arg(c, Mix);
    if (m.a != 6.5 || m.b != 7 || __dualcc_va_arg(c, double) != 8.5)
        return 4;
    __dualcc_va_end(c);
    return 0;
}
static int vector(int n, ...) {
    Cursor c;
    __dualcc_va_start(c, n);
    for (int j = 0; j < 7; j++) {
        if (__dualcc_va_arg(c, double) != 1.25)
            return 5;
    }
    Three t = __dualcc_va_arg(c, Three);
    double last = __dualcc_va_arg(c, double);
    __dualcc_va_end(c);
    return t.a != 1.5 || t.b != 2.25 || t.c != -3.75 || last != 42. ? 6 : 0;
}
static Three change(Three t) {
    t.c = t.a;
    return t;
}
int main(void) {
    Pair p = {55, 56};
    Mix m = {6.5, 7};
    Three t = {1.5, 2.25, -3.75};
    int x = split(6, 1L, 2L, 3L, 4L, 5L, 6L, p, 57L);
    if (x)
        return x;
    x = rollback(5, 1L, 2L, 3L, 4L, 5L, m, 8.5);
    if (x)
        return x;
    if (change(t).c != 1.5 || t.c != -3.75)
        return 7;
    return vector(7, 1.25, 1.25, 1.25, 1.25, 1.25, 1.25, 1.25, t, 42.);
}
