/* SPDX-License-Identifier: Apache-2.0 */
static int add(int x) {
    return x + 1;
}
static int (*handler)(int) = add;
static const char *data = "A";
static int counter;
int probe(void) {
    counter++;
    return handler(*data) + counter - 1;
}
typedef struct {
    double f;
    long i;
} Mixed;
typedef struct {
    long a, b, c;
} Wide;
typedef struct {
    void *a, *b, *c;
    int i, j;
} List[1];
Mixed mixed(Mixed x) {
    x.i++;
    return x;
}
Wide wide(Wide x) {
    return x;
}
long sum(long n, ...) {
    List ap;
    __dualcc_va_start(ap, n);
    long v = 0;
    for (int j = 1; j <= 9; j++) {
        long x = __dualcc_va_arg(ap, long);
        if (j == 5 || j == 9)
            v += x;
    }
    for (int j = 10; j <= 18; j++) {
        double x = __dualcc_va_arg(ap, double);
        if (j >= 17)
            v += (long)x;
    }
    __dualcc_va_end(ap);
    return v;
}
