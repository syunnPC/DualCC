/* SPDX-License-Identifier: Apache-2.0 */
#include "fp.h"
#include <ctype.h>
/* A finite binary value is an integer times 2^e. For negative e,
   multiplying by 5^-e leaves a terminating decimal with scale -e. */
static int expand(char *digits, unsigned long m, int e) {
    unsigned a[90];
    int n = 0;
    do {
        a[n++] = m % 1000000000;
        m /= 1000000000;
    } while (m);
    unsigned factor = e < 0 ? 5 : 2;
    for (int k = abs(e); k; k--) {
        unsigned long carry = 0;
        for (int j = 0; j < n; j++) {
            carry += (unsigned long)a[j] * factor;
            a[j] = carry % 1000000000;
            carry /= 1000000000;
        }
        if (carry) {
            a[n++] = (unsigned)carry;
        }
    }
    int len = 0;
    while (n) {
        unsigned v = a[--n];
        for (int i = 8; i >= 0; i--) {
            digits[len + i] = (char)(v % 10);
            v /= 10;
        }
        len += 9;
    }
    int zero = 0;
    while (zero < len - 1 && !digits[zero]) {
        zero++;
    }
    memmove(digits, digits + zero, len - zero);
    return len - zero;
}
static int exponent_text(char *s, int e, int hex, int upper) {
    int n = 0;
    s[n++] = (char)(hex ? (upper ? 'P' : 'p') : (upper ? 'E' : 'e'));
    s[n++] = e < 0 ? '-' : '+';
    e = abs(e);
    char buf[12];
    int i = 0;
    do {
        buf[i++] = (char)('0' + e % 10);
        e /= 10;
    } while (e);
    if (!hex && i == 1) {
        s[n++] = '0';
    }
    while (i) {
        s[n++] = buf[--i];
    }
    return n;
}
static int increment(char *digits, int len, int keep, int base, int neg) {
    if (keep >= len) {
        return 0;
    }
    int next = keep < 0 ? 0 : digits[keep], tail = 0;
    for (int i = keep < 0 ? 0 : keep + 1; i < len; i++) {
        tail |= digits[i];
    }
    if (!next && !tail) {
        return 0;
    }
    int mode = fegetround();
    if (mode) {
        return mode == (neg ? FE_DOWNWARD : FE_UPWARD);
    }
    return next > base / 2 || (next == base / 2 && (tail || (keep > 0 && (digits[keep - 1] & 1))));
}
/* Keep a run of trailing precision zeroes separate from the finite
   expansion so even a very large requested precision uses bounded storage. */
int __dc_decimal(char *s, double x, int fmt, int prec, int alt, int neg, int *zeros) {
    int upper = isupper(fmt);
    fmt = tolower(fmt);
    int hex = fmt == 'a';
    const char *alphabet = upper ? "0123456789ABCDEF" : "0123456789abcdef";
    unsigned long v = bits(x) & ~SIGN, m = v & ((1UL << 52) - 1);
    int e = (int)(v >> 52);
    if (e) {
        m |= 1UL << 52;
    }
    e = v ? (e ? e - 1023 : -1022) : 0;
    char digits[820];
    int len;
    if (hex) {
        len = 14;
        for (int i = 0; i < 14; i++) {
            digits[i] = (char)((m >> (52 - 4 * i)) & 15);
        }
        if (prec < 0) {
            prec = 13;
            while (prec && !digits[prec]) {
                prec--;
            }
        }
    } else {
        int scale = m ? e - 52 : 0;
        len = expand(digits, m, scale);
        e = len - 1 + (scale < 0 ? scale : 0);
        if (prec < 0) {
            prec = 6;
        }
        if (fmt == 'g' && !prec) {
            prec = 1;
        }
    }
    int extra = prec > 1100 ? prec - 1100 : 0;
    prec -= extra;
    int keep = fmt == 'g' ? prec : prec + 1 + (fmt == 'f' ? e : 0);
    if (keep < len) {
        int up = increment(digits, len, keep, hex ? 16 : 10, neg);
        len = keep < 0 ? 0 : keep;
        if (up) {
            int i = len;
            while (i && digits[i - 1] == (hex ? 15 : 9)) {
                digits[--i] = 0;
            }
            if (i) {
                digits[i - 1]++;
            } else {
                digits[0] = 1;
                len = 1;
                e += 1 - keep;
            }
        }
    }
    int exp_form = hex || fmt == 'e' || (fmt == 'g' && (e < -4 || e >= prec));
    if (fmt == 'g') {
        prec -= exp_form ? 1 : e + 1;
        if (!alt) {
            extra = 0;
            while (len > 0 && len <= (int)sizeof digits && digits[len - 1] == 0) {
                len--;
            }
            int significant = len - (exp_form ? 1 : e + 1);
            if (prec > significant) {
                prec = significant > 0 ? significant : 0;
            }
        }
    }
    int n = 0, first = exp_form ? 0 : e;
    if (first < 0) {
        s[n++] = '0';
    }
    for (int j = 0; j <= first; j++) {
        s[n++] = j < len ? alphabet[(int)digits[j]] : '0';
    }
    if (prec || alt || extra) {
        s[n++] = '.';
    }
    for (int i = 1; i <= prec; i++) {
        int j = first + i;
        s[n++] = j >= 0 && j < len ? alphabet[(int)digits[j]] : '0';
    }
    *zeros = extra;
    if (exp_form) {
        n += exponent_text(s + n, e, hex, upper);
    }
    s[n] = 0;
    return n;
}
