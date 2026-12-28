/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/abi.h"
static size_t homogeneous(IRType *t, IRType **base) {
    if (isfp(t)) {
        if (*base && *base != t) {
            return 0;
        }
        *base = t;
        return 1;
    }
    if (!isobj(t) || t->size > 32) {
        return 0;
    }
    size_t count = 0;
    for (size_t j = 0; j < t->fields.len; j++) {
        Field *v = t->fields.data[j];
        size_t n = homogeneous(v->type, base);
        if (!n) {
            return 0;
        }
        if (same(t->code, "union")) {
            if (n > count) {
                count = n;
            }
        } else {
            count += n;
        }
    }
    return count && count <= 4 && count * (*base)->size == t->size ? count : 0;
}
void aapcs(Cursor *s, Arg *a, bool result) {
    IRType *t = a->type, *base = NULL;
    bool winvar = s->windows && s->variadic && !result;
    size_t h = winvar ? 0 : homogeneous(t, &base);
    if (h) {
        size_t fp = result ? 0 : s->fp;
        if (fp + h > 8) {
            s->fp = 8;
            stack_arg(s, a);
            return;
        }
        for (size_t j = 0; j < h; j++) {
            lane(a, VEC, fp + j, j * base->size, base->size);
        }
        if (!result) {
            s->fp += h;
        }
        return;
    }
    a->indirect = t->size > 16;
    if (result && a->indirect) {
        return;
    }
    size_t size = a->indirect ? 8 : t->size, n = (size + 7) / 8;
    size_t gp = result ? 0 : s->gp;
    if (!a->indirect && t->align == 16) {
        gp = (gp + 1) & ~(size_t)1;
        if (winvar && gp >= 8) {
            s->stack = align_size(s->c, s->stack, 16);
        }
    }
    if (gp + n > 8 && !winvar) {
        s->gp = 8;
        stack_arg(s, a);
        return;
    }
    for (size_t j = 0; j < n; j++) {
        size_t bytes = size - 8 * j;
        if (bytes > 8) {
            bytes = 8;
        }
        if (gp < 8) {
            lane(a, GP, gp++, 8 * j, bytes);
        } else {
            lane(a, STACK, s->stack, 8 * j, bytes);
            s->stack = add_size(s->c, s->stack, 8);
        }
    }
    if (!result) {
        s->gp = gp;
    }
}
