/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_UCHAR_H
#define _DUALCC_UCHAR_H
typedef unsigned long size_t;
#ifndef __DC_MB
#define __DC_MB
typedef struct {
    unsigned __code, __need, __min, __surrogate;
} mbstate_t;
#endif
typedef unsigned short char16_t;
typedef unsigned char32_t;
size_t mbrtoc16(char16_t *restrict, const char *restrict, size_t, mbstate_t *restrict);
size_t c16rtomb(char *restrict, char16_t, mbstate_t *restrict);
size_t mbrtoc32(char32_t *restrict, const char *restrict, size_t, mbstate_t *restrict);
size_t c32rtomb(char *restrict, char32_t, mbstate_t *restrict);
#endif
