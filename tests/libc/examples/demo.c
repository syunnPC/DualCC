/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
double dot_pairs(unsigned, ...);
int main(void) {
    int n;
    double v;
    if (scanf("%d%lf", &n, &v) != 2) {
        return 2;
    }
    if (dot_pairs(1u, n, v) != n * v) {
        return 3;
    }
    return printf("i=%d x=%.17g\n", n, v) < 0;
}
