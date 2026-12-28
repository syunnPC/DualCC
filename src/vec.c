/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/base.h"
void push(Context *c, Vec *v, void *item) {
    if (v->len == v->cap) {
        size_t cap = v->cap ? mul_size(c, v->cap, 2) : 4;
        void **p = alloc_array(c, cap, sizeof *p);
        if (v->len) {
            memcpy(p, v->data, mul_size(c, v->len, sizeof *p));
        }
        v->data = p;
        v->cap = cap;
    }
    v->data[v->len++] = item;
}
void *pop(Vec *v) {
    return v->len ? v->data[--v->len] : NULL;
}
void *last(const Vec *v) {
    return v->len ? v->data[v->len - 1] : NULL;
}
void extend(Context *c, Vec *dst, const Vec *src) {
    size_t n = src->len;
    for (size_t i = 0; i < n; i++) {
        push(c, dst, src->data[i]);
    }
}
