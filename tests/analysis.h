/* SPDX-License-Identifier: Apache-2.0 */
#define __dualcc_va_start(a, b) ((void)(a))
#define __dualcc_va_arg(a, t) (*(t *)__dc_analyze_arg((a), sizeof(t)))
#define __dualcc_va_copy(a, b) (*(a) = *(b))
#define __dualcc_va_end(a) ((void)(a))
#define __dualcc_offsetof(t, m) __builtin_offsetof(t, m)
void *__dc_analyze_arg(void *, unsigned long);
int __dualcc_setjmp(void *);
