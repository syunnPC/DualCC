/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
_Thread_local int __dc_errno;
unsigned long __dc_page = DC_DEFAULT_PAGE, __dc_random;
char **__dc_env;
long __dc_result(long r) {
    if (r < 0 && r >= -DC_MAX_ERRNO) {
        errno = (int)-r;
        return -1;
    }
    return r;
}
void __dc_start(unsigned long *sp) {
    __dc_env = (char **)(sp + *sp + 2);
    char **p = __dc_env;
    while (*p) {
        ++p;
    }
    for (unsigned long *a = (unsigned long *)(p + 1); a[0]; a += 2) {
        if (a[0] == DC_AT_PAGESZ && a[1]) {
            __dc_page = a[1];
        }
        if (a[0] == DC_AT_RANDOM) {
            memcpy(&__dc_random, (void *)a[1], sizeof __dc_random);
        }
    }
    __dualcc_fenv(2, 0);
    __dualcc_fenv(3, 0);
    __dc_streams();
}
