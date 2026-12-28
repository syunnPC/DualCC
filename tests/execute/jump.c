/* SPDX-License-Identifier: Apache-2.0 */
_Alignas(16) static long buf[3];
static void inner(int n) {
    if (n) {
        inner(n - 1);
        return;
    }
    __dualcc_longjmp(buf, 0);
}
int main(void) {
    volatile int n = 0;
    int x = __dualcc_setjmp(buf);
    if (x == 0) {
        n = 1;
        inner(4);
        return 1;
    }
    if (x == 1 && n == 1) {
        n = 2;
        __dualcc_longjmp(buf, -42);
    }
    return n != 2 || x != -42;
}
