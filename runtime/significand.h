/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DC_SIGNIFICAND_H
#define DC_SIGNIFICAND_H

/* Binary64 midpoints have at most 768 significant decimal digits. A single
   trailing digit records whether the discarded suffix was nonzero. */
enum { DC_DECIMAL_DIGITS = 800, DC_HEX_DIGITS = 64 };
typedef struct {
    char digits[DC_DECIMAL_DIGITS + 1];
    int count, sticky;
    long scale;
} Significand;
static void append_digit(Significand *s, int d, int hex, int fraction) {
    s->scale -= fraction;
    if (s->count || d) {
        if (s->count < (hex ? DC_HEX_DIGITS : DC_DECIMAL_DIGITS)) {
            s->digits[s->count++] = (char)d;
        } else {
            s->scale++;
            s->sticky |= d;
        }
    }
}
static int finish_digits(Significand *s, int hex, long exponent) {
    if (s->sticky) {
        s->digits[s->count++] = 1;
        s->scale--;
    }
    while (s->count && !s->digits[s->count - 1]) {
        s->count--;
        s->scale++;
    }
    long e = exponent + s->scale * (hex ? 4 : 1);
    return e > 5000 ? 5000 : e < -5000 ? -5000 : (int)e;
}
#endif
