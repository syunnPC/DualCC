/* SPDX-License-Identifier: Apache-2.0 */
int __dualcc_fenv(int op, int arg);
#include "big.h"
static U arithmetic(U x, U y, int f, int op) {
    U sign = sign_mask(f), inf = infinity(f);
    int sx = !!(x & sign), sy = !!(y & sign) ^ (op == 1);
    x &= sign - 1;
    y &= sign - 1;
    if (x > inf || y > inf) {
        if (signaling(x, f) || signaling(y, f)) {
            raise_bits(1);
        }
        return nan_value(f);
    }
    U s = sx != sy ? sign : 0;
    int ex = exponent(x, f), ey = exponent(y, f);
    U mx = mantissa(x, f), my = mantissa(y, f);
    Big a, b, den;
    init(&den, 1);
    if (op < 2) {
        if (x == inf && y == inf && s) {
            raise_bits(1);
            return nan_value(f);
        }
        if (y > x) {
            return arithmetic(y | (sy ? sign : 0), x | (sx ? sign : 0), f, 0);
        }
        if (x == inf) {
            return inf | (sx ? sign : 0);
        }
        if (x == y && s) {
            return __dualcc_fenv(0, 0) == 1 ? sign : 0;
        }
        init(&a, mx);
        init(&b, my);
        shift(&a, &a, ex - ey);
        combine(&a, &b, sx != sy);
        return pack(&a, &den, ey, sx, f);
    }
    if (op == 2) {
        if ((x == inf && !y) || (y == inf && !x)) {
            raise_bits(1);
            return nan_value(f);
        }
        if (x == inf || y == inf) {
            return inf | s;
        }
        product(&a, mx, my);
        return pack(&a, &den, ex + ey, sx != sy, f);
    }
    if ((x == inf && y == inf) || (!x && !y)) {
        raise_bits(1);
        return nan_value(f);
    }
    if (x == inf) {
        return s | inf;
    }
    if (!y) {
        raise_bits(2);
        return s | inf;
    }
    if (y == inf || !x) {
        return s;
    }
    init(&a, mx);
    init(&den, my);
    return pack(&a, &den, ex - ey, sx != sy, f);
}
static W predicate(U x, U y, int f, int op) {
    U s = sign_mask(f), a = x & (s - 1), b = y & (s - 1);
    if (a > infinity(f) || b > infinity(f)) {
        if (signaling(a, f) || signaling(b, f) || (op >= 2 && op <= 5)) {
            raise_bits(1);
        }
        return op == 1 || op == 6;
    }
    int eq = x == y || (!a && !b);
    int lt = !eq && ((x ^ y) & s ? !!(x & s) : x & s ? a > b : a < b);
    if (op == 0) {
        return eq;
    }
    if (op == 1) {
        return !eq;
    }
    if (op == 2) {
        return lt;
    }
    if (op == 3) {
        return lt || eq;
    }
    if (op == 4) {
        return !lt && !eq;
    }
    if (op == 5) {
        return !lt;
    }
    return 0;
}
static U change(U x, int f, int to) {
    U s = sign_mask(f), v = x & (s - 1);
    int negative = !!(x & s);
    if (v > infinity(f)) {
        if (signaling(v, f)) {
            raise_bits(1);
        }
        return nan_value(to);
    }
    if (v == infinity(f)) {
        return infinity(to) | (negative ? sign_mask(to) : 0);
    }
    Big a, q;
    init(&a, mantissa(v, f));
    init(&q, 1);
    return pack(&a, &q, exponent(v, f), negative, to);
}
static U from_int(U x, int width, int is_signed, int f) {
    int sign = is_signed && ((x >> (width - 1)) & 1);
    if (sign) {
        x = 0 - x;
        if (width == 32) {
            x = (W)x;
        }
    }
    Big p, q;
    init(&p, x);
    init(&q, 1);
    return pack(&p, &q, 0, sign, f);
}
static U to_int(U x, int f, int width, int is_signed) {
    int sign = !!(x & sign_mask(f));
    x &= sign_mask(f) - 1;
    int e = exponent(x, f);
    U m = mantissa(x, f);
    U limit = is_signed     ? unit(width - 1) - (sign ? 0 : 1)
              : sign        ? 0
              : width == 64 ? ~0ul
                            : unit(width) - 1;
    if (e >= 0) {
        if (e >= 64 || m > (limit >> e)) {
            raise_bits(1);
            return 0;
        }
        m <<= e;
    } else {
        U n = e <= -64 ? 0 : m >> (-e);
        if (n > limit) {
            raise_bits(1);
            return 0;
        }
        if (m && (e <= -64 || (n << (-e)) != m)) {
            raise_bits(16);
        }
        m = n;
    }
    return sign ? 0 - m : m;
}

W D_fp_add_f32(W x, W y) {
    return (W)arithmetic(x, y, 23, 0);
}
W D_fp_sub_f32(W x, W y) {
    return (W)arithmetic(x, y, 23, 1);
}
W D_fp_mul_f32(W x, W y) {
    return (W)arithmetic(x, y, 23, 2);
}
W D_fp_div_f32(W x, W y) {
    return (W)arithmetic(x, y, 23, 3);
}
W D_cmp_eq_f32(W x, W y) {
    return (W)predicate(x, y, 23, 0);
}
W D_cmp_ne_f32(W x, W y) {
    return (W)predicate(x, y, 23, 1);
}
W D_cmp_lt_f32(W x, W y) {
    return (W)predicate(x, y, 23, 2);
}
W D_cmp_le_f32(W x, W y) {
    return (W)predicate(x, y, 23, 3);
}
W D_cmp_gt_f32(W x, W y) {
    return (W)predicate(x, y, 23, 4);
}
W D_cmp_ge_f32(W x, W y) {
    return (W)predicate(x, y, 23, 5);
}
W D_cmp_unordered_f32(W x, W y) {
    return (W)predicate(x, y, 23, 6);
}
W D_fp_sitof_i32_f32(W x) {
    return (W)from_int(x, 32, 1, 23);
}
W D_fp_ftosi_f32_i32(W x) {
    return (W)to_int(x, 23, 32, 1);
}
W D_fp_uitof_i32_f32(W x) {
    return (W)from_int(x, 32, 0, 23);
}
W D_fp_ftoui_f32_i32(W x) {
    return (W)to_int(x, 23, 32, 0);
}
W D_fp_sitof_i64_f32(U x) {
    return (W)from_int(x, 64, 1, 23);
}
U D_fp_ftosi_f32_i64(W x) {
    return (U)to_int(x, 23, 64, 1);
}
W D_fp_uitof_i64_f32(U x) {
    return (W)from_int(x, 64, 0, 23);
}
U D_fp_ftoui_f32_i64(W x) {
    return (U)to_int(x, 23, 64, 0);
}
U D_fp_fwidth_f32_f64(W x) {
    return (U)change(x, 23, 52);
}
U D_fp_add_f64(U x, U y) {
    return (U)arithmetic(x, y, 52, 0);
}
U D_fp_sub_f64(U x, U y) {
    return (U)arithmetic(x, y, 52, 1);
}
U D_fp_mul_f64(U x, U y) {
    return (U)arithmetic(x, y, 52, 2);
}
U D_fp_div_f64(U x, U y) {
    return (U)arithmetic(x, y, 52, 3);
}
W D_cmp_eq_f64(U x, U y) {
    return (W)predicate(x, y, 52, 0);
}
W D_cmp_ne_f64(U x, U y) {
    return (W)predicate(x, y, 52, 1);
}
W D_cmp_lt_f64(U x, U y) {
    return (W)predicate(x, y, 52, 2);
}
W D_cmp_le_f64(U x, U y) {
    return (W)predicate(x, y, 52, 3);
}
W D_cmp_gt_f64(U x, U y) {
    return (W)predicate(x, y, 52, 4);
}
W D_cmp_ge_f64(U x, U y) {
    return (W)predicate(x, y, 52, 5);
}
W D_cmp_unordered_f64(U x, U y) {
    return (W)predicate(x, y, 52, 6);
}
U D_fp_sitof_i32_f64(W x) {
    return (U)from_int(x, 32, 1, 52);
}
W D_fp_ftosi_f64_i32(U x) {
    return (W)to_int(x, 52, 32, 1);
}
U D_fp_uitof_i32_f64(W x) {
    return (U)from_int(x, 32, 0, 52);
}
W D_fp_ftoui_f64_i32(U x) {
    return (W)to_int(x, 52, 32, 0);
}
W D_fp_fwidth_f64_f32(U x) {
    return (W)change(x, 52, 23);
}
U D_fp_sitof_i64_f64(U x) {
    return (U)from_int(x, 64, 1, 52);
}
U D_fp_ftosi_f64_i64(U x) {
    return (U)to_int(x, 52, 64, 1);
}
U D_fp_uitof_i64_f64(U x) {
    return (U)from_int(x, 64, 0, 52);
}
U D_fp_ftoui_f64_i64(U x) {
    return (U)to_int(x, 52, 64, 0);
}
