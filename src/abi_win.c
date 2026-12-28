/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/abi.h"
void win64(Cursor *s, Arg *a, bool result) {
    size_t n = a->type->size;
    a->indirect = n > 8 || (n & (n - 1));
    if (result && a->indirect) {
        s->gp = 1;
        return;
    }
    if (!result && s->gp >= 4) {
        stack_arg(s, a);
        return;
    }
    size_t pos = result ? 0 : s->gp++;
    bool fp = isfp(a->type);
    lane(a, fp ? VEC : GP, pos, 0, a->indirect ? 8 : n);
    if (fp && s->variadic && !result) {
        lane(a, GP, pos, 0, n);
    }
}
