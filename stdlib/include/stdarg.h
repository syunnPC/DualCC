/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_STDARG_H
#define _DUALCC_STDARG_H
#ifndef __DC_VA
#define __DC_VA
typedef struct {
    unsigned char *__stack, *__gp_end, *__fp_end;
    int __gp, __fp;
} __dc_va[1];
#endif
typedef __dc_va va_list;
#define va_start(a, b) __dualcc_va_start((a), b)
#define va_arg(a, t) __dualcc_va_arg((a), t)
#define va_copy(a, b) __dualcc_va_copy((a), (b))
#define va_end(a) __dualcc_va_end((a))
#endif
