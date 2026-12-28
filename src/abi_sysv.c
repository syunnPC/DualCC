/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/abi.h"
static bool chunks(IRType *t, size_t off, Bank *classes) {
    if (off % t->align) {
        return false;
    }
    if (isobj(t)) {
        for (size_t j = 0; j < t->fields.len; j++) {
            Field *v = t->fields.data[j];
            if (!chunks(v->type, off + v->offset, classes)) {
                return false;
            }
        }
    } else if (!isfp(t)) {
        classes[off / 8] = GP;
    } else if (classes[off / 8] != GP) {
        classes[off / 8] = VEC;
    }
    return true;
}
void sysv(Cursor *s, Arg *a, bool result) {
    IRType *t = a->type;
    Bank classes[2] = {STACK, STACK};
    if (t->size > 16 || !chunks(t, 0, classes)) {
        if (result) {
            a->indirect = true;
            s->gp = 1;
        } else {
            stack_arg(s, a);
        }
        return;
    }
    size_t gp = result ? 0 : s->gp, fp = result ? 0 : s->fp;
    for (size_t j = 0; j < 2; j++) {
        if (classes[j] != STACK) {
            size_t n = t->size - j * 8;
            lane(a, classes[j], classes[j] == GP ? gp++ : fp++, j * 8, n > 8 ? 8 : n);
        }
    }
    if (!result) {
        if (gp > 6 || fp > 8) {
            a->count = 0;
            stack_arg(s, a);
        } else {
            s->gp = gp;
            s->fp = fp;
        }
    }
}
