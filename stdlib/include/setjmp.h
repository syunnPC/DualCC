/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_SETJMP_H
#define _DUALCC_SETJMP_H
typedef struct {
    _Alignas(16) unsigned long __cells[3];
} jmp_buf[1];
#define setjmp(x) __dualcc_setjmp((x))
_Noreturn void longjmp(jmp_buf, int);
#endif
