/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <setjmp.h>
_Noreturn void longjmp(jmp_buf env, int x) {
    __dualcc_longjmp(env, x);
}
