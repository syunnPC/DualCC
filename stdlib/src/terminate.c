/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
typedef void (*Callback)(void);
typedef struct {
    Callback *v;
    size_t n, cap;
} Registry;
static Registry normal, quick;
static int add(Registry *r, Callback f) {
    if (r->n == r->cap) {
        if (r->cap > SIZE_MAX / (2 * sizeof f)) {
            return -1;
        }
        size_t cap = r->cap ? 2 * r->cap : 32;
        Callback *p = realloc(r->v, cap * sizeof f);
        if (!p) {
            return -1;
        }
        r->v = p;
        r->cap = cap;
    }
    r->v[r->n++] = f;
    return 0;
}
int atexit(Callback f) {
    return add(&normal, f);
}
int at_quick_exit(Callback f) {
    return add(&quick, f);
}
_Noreturn void _Exit(int status) {
    __dualcc_halt(status);
}
_Noreturn void quick_exit(int status) {
    while (quick.n) {
        quick.v[--quick.n]();
    }
    _Exit(status);
}
_Noreturn void exit(int status) {
    while (normal.n) {
        normal.v[--normal.n]();
    }
    __dc_closeall();
    _Exit(status);
}
