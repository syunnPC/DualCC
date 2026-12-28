/* SPDX-License-Identifier: Apache-2.0 */
typedef unsigned long U;
typedef unsigned W;
#ifndef DC_LIMBS
#define DC_LIMBS 68
#endif

/* Two binary64 addends span at most 2098 bits, including the carry.
   Division and conversion need fewer limbs even at the subnormal boundary. */
typedef struct {
    W v[DC_LIMBS];
    int n;
} Big;

static void init(Big *a, U x) {
    a->v[0] = (W)x;
    a->v[1] = (W)(x >> 32);
    a->n = a->v[1] ? 2 : x ? 1 : 0;
}
static int compare(const Big *a, const Big *b) {
    if (a->n != b->n) {
        return a->n - b->n;
    }
    for (int j = a->n; j;) {
        j--;
        if (a->v[j] != b->v[j]) {
            return a->v[j] > b->v[j] ? 1 : -1;
        }
    }
    return 0;
}
static void trim(Big *a) {
    while (a->n && a->v[a->n - 1] == 0) {
        a->n--;
    }
}
static int length(const Big *a) {
    if (!a->n) {
        return 0;
    }
    W x = a->v[a->n - 1];
    int bits = 32 * (a->n - 1);
    while (x) {
        bits++;
        x >>= 1;
    }
    return bits;
}
static void shift(Big *d, const Big *a, int count) {
    int words = count / 32, bits = count % 32;
    if (!a->n) {
        d->n = 0;
        return;
    }
    int n = a->n;
    W high = (W)((U)a->v[n - 1] >> (32 - bits));
    d->n = n + words;
    if (high) {
        d->v[d->n++] = high;
    }
    for (int j = n; j;) {
        j--;
        U v = (U)a->v[j] << bits;
        if (j) {
            v |= (U)a->v[j - 1] >> (32 - bits);
        }
        d->v[words + j] = (W)v;
    }
    for (int j = 0; j < words; j++) {
        d->v[j] = 0;
    }
    trim(d);
}
static void combine(Big *a, const Big *b, int subtract) {
    int n = a->n > b->n ? a->n : b->n;
    U carry = (U)subtract;
    for (int j = 0; j < n; j++) {
        W x = j < a->n ? a->v[j] : 0, y = j < b->n ? b->v[j] : 0;
        U v = carry + x + (subtract ? ~y : y);
        a->v[j] = (W)v;
        carry = v >> 32;
    }
    a->n = n;
    if (!subtract && carry) {
        a->v[a->n++] = (W)carry;
    }
    trim(a);
}
static void product(Big *p, U x, U y) {
    Big a, b;
    init(&a, x);
    init(&b, y);
    p->n = a.n + b.n;
    for (int j = 0; j < p->n; j++) {
        p->v[j] = 0;
    }
    for (int j = 0; j < a.n; j++) {
        U carry = 0;
        for (int k = 0; k < b.n; k++) {
            U z = (U)a.v[j] * b.v[k] + p->v[j + k] + carry;
            p->v[j + k] = (W)z;
            carry = z >> 32;
        }
        p->v[j + b.n] = (W)carry;
    }
    trim(p);
}
#ifdef DC_CONSTANT_FOLD
#define DC_ROUND_MODE() 0
static void raise_bits(int bits) {
    (void)bits;
}
#else
#define DC_ROUND_MODE() __dualcc_fenv(0, 0)
static void raise_bits(int bits) {
    if (bits) {
        __dualcc_fenv(3, __dualcc_fenv(1, 0) | bits);
    }
}
#endif
static U unit(int f) {
    return 1ul << f;
}
static int bias(int f) {
    return f == 23 ? 127 : 1023;
}
static U infinity(int f) {
    return (U)(2 * bias(f) + 1) << f;
}
static U sign_mask(int f) {
    return unit(f == 23 ? 31 : 63);
}
static U nan_value(int f) {
    return infinity(f) | (unit(f) >> 1);
}
static inline int signaling(U x, int f) {
    return x > infinity(f) && !(x & (unit(f) >> 1));
}
static int exponent(U x, int f) {
    int e = (int)(x >> f);
    return (e ? e : 1) - bias(f) - f;
}
static U mantissa(U x, int f) {
    return (x & (unit(f) - 1)) | (x >= unit(f) ? unit(f) : 0);
}
static U divide(Big *p, const Big *q) {
    U m = 0;
    Big tmp;
    for (int j = length(p) - length(q); j >= 0; j--) {
        shift(&tmp, q, j);
        if (compare(p, &tmp) >= 0) {
            combine(p, &tmp, 1);
            m |= unit(j);
        }
    }
    return m;
}
static U limb(const Big *a, unsigned i) {
    return i < DC_LIMBS && i < (unsigned)a->n ? a->v[i] : 0;
}
static U window(const Big *a, unsigned offset) {
    unsigned i = offset / 32, shift_bits = offset % 32;
    U lo = (limb(a, i) | (limb(a, i + 1) << 32)) >> shift_bits;
    if (shift_bits) {
        lo |= limb(a, i + 2) << (64 - shift_bits);
    }
    return lo;
}
static U pack(Big *p, Big *q, int e, int sign, int f) {
    U s = sign ? sign_mask(f) : 0;
    if (!p->n) {
        return s;
    }
    int mode = DC_ROUND_MODE();
    int dyadic = q->n == 1 && q->v[0] == 1;
    int gap = length(p) - (dyadic ? 1 : length(q));
    Big tmp;
    int cmp = 0;
    if (!dyadic) {
        if (gap >= 0) {
            shift(&tmp, q, gap);
            cmp = compare(p, &tmp);
        } else {
            shift(&tmp, p, -gap);
            cmp = compare(&tmp, q);
        }
    }
    int k = gap + e - (cmp < 0);
    int low = 1 - bias(f);
    if (k < low) {
        k = low;
    }
    int shift_count = e - k + f;
    int away = mode == (sign ? 1 : 2);
    int inexact = 0, half = 0;
    U m;
    if (dyadic) {
        if (shift_count >= 0) {
            /* For a nonzero significand the left shift is bounded by f. */
            m = window(p, 0) << (shift_count & 63);
        } else {
            int cut = -shift_count - 1;
            U v = window(p, cut);
            m = v >> 1;
            W sticky = 0;
            for (int i = 0; i < cut / 32 && i < p->n; i++) {
                sticky |= p->v[i];
            }
            if (cut / 32 < p->n) {
                sticky |= p->v[cut / 32] & ((1U << (cut % 32)) - 1);
            }
            inexact = sticky || (v & 1);
            half = (v & 1) ? (sticky != 0) : -1;
        }
    } else {
        if (shift_count > 0) {
            shift(p, p, shift_count);
        } else {
            shift(q, q, -shift_count);
        }
        m = divide(p, q);
        inexact = p->n != 0;
        shift(&tmp, p, 1);
        half = compare(&tmp, q);
    }
    if (inexact && (away || (!mode && (half > 0 || (!half && (m & 1)))))) {
        m++;
    }
    if (m >= unit(f + 1)) {
        m >>= 1;
        k++;
    }
    if (k > bias(f)) {
        raise_bits(20);
        return s | (infinity(f) - (!away && mode != 0));
    }
    if (inexact) {
        raise_bits(16 | (m < unit(f) ? 8 : 0));
    }
    return s | (((U)(k + bias(f) - 1) << f) + m);
}
