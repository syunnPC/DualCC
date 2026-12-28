/* SPDX-License-Identifier: Apache-2.0 */
#include "../runtime/float.c"

int __dualcc_fenv(int op, int arg) {
    (void)op;
    (void)arg;
    return 0;
}

int main(void) {
    Big a = {.v = {[DC_LIMBS - 1] = 1}, .n = DC_LIMBS};
    shift(&a, &a, 0);
    if (a.n != DC_LIMBS || a.v[DC_LIMBS - 1] != 1) {
        return 1;
    }
    init(&a, 1);
    shift(&a, &a, 32 * DC_LIMBS - 1);
    if (a.n != DC_LIMBS || a.v[DC_LIMBS - 1] != 0x80000000U) {
        return 1;
    }
    init(&a, 3);
    shift(&a, &a, 32 * (DC_LIMBS - 2) + 31);
    return a.n != DC_LIMBS || a.v[DC_LIMBS - 1] != 1 || a.v[DC_LIMBS - 2] != 0x80000000U;
}
