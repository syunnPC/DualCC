/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
_Noreturn void __dc_assert(const char *expr, const char *file, int line, const char *fn) {
    fprintf(stderr, "%s:%d: %s: assertion failed: %s\n", file, line, fn, expr);
    fflush(stderr);
    abort();
}
