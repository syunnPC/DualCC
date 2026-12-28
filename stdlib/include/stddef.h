/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_STDDEF_H
#define _DUALCC_STDDEF_H
typedef unsigned long size_t;
typedef int wchar_t;
#define NULL ((void *)0)
typedef long ptrdiff_t;
typedef struct {
    _Alignas(16) unsigned char __data[16];
} max_align_t;
#define offsetof(t, m) __dualcc_offsetof(t, m)
#endif
