/* SPDX-License-Identifier: Apache-2.0 */
/* Binary64 midpoints have at most 768 significant decimal digits.
   128 limbs also cover a 106-bit product aligned against the least subnormal. */
#define DC_LIMBS 128
#include "big.h"
static void digit(Big *a, unsigned base, unsigned value) {
    U carry = value;
    for (int i = 0; i < a->n; i++) {
        carry += (U)a->v[i] * base;
        a->v[i] = (unsigned)carry;
        carry >>= 32;
    }
    if (carry) {
        a->v[a->n++] = (unsigned)carry;
    }
}
static int ratio(Big *a, Big *b, const char *digits, int n, int base, int e) {
    init(a, 0);
    init(b, 1);
    if (!n) {
        return 0;
    }
    if ((base == 10 && n + e > 310) || (base == 16 && 4 * n + e > 1030)) {
        init(a, 1);
        e = 1100;
    } else if ((base == 10 && n + e < -325) || (base == 16 && 4 * n + e < -1076)) {
        init(a, 1);
        e = -1100;
    } else {
        for (int i = 0; i < n; i++) {
            digit(a, base, digits[i]);
        }
        if (base == 10) {
            for (int i = 0; i < (e < 0 ? -e : e); i++) {
                digit(e < 0 ? b : a, 5, 0);
            }
        }
    }
    return e;
}
