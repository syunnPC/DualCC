/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_STDINT_H
#define _DUALCC_STDINT_H
typedef signed char int8_t;
typedef unsigned char uint8_t;
#define INT8_MAX 127
#define INT8_MIN (-INT8_MAX - 1)
#define UINT8_MAX 255
typedef signed char int_least8_t;
typedef unsigned char uint_least8_t;
#define INT_LEAST8_MAX 127
#define INT_LEAST8_MIN (-INT_LEAST8_MAX - 1)
#define UINT_LEAST8_MAX 255
typedef signed char int_fast8_t;
typedef unsigned char uint_fast8_t;
#define INT_FAST8_MAX 127
#define INT_FAST8_MIN (-INT_FAST8_MAX - 1)
#define UINT_FAST8_MAX 255
#define INT8_C(x) x
#define UINT8_C(x) x
typedef short int16_t;
typedef unsigned short uint16_t;
#define INT16_MAX 32767
#define INT16_MIN (-INT16_MAX - 1)
#define UINT16_MAX 65535
typedef short int_least16_t;
typedef unsigned short uint_least16_t;
#define INT_LEAST16_MAX 32767
#define INT_LEAST16_MIN (-INT_LEAST16_MAX - 1)
#define UINT_LEAST16_MAX 65535
typedef int int_fast16_t;
typedef unsigned int uint_fast16_t;
#define INT_FAST16_MIN INT32_MIN
#define INT_FAST16_MAX INT32_MAX
#define UINT_FAST16_MAX UINT32_MAX
#define INT16_C(x) x
#define UINT16_C(x) x
typedef int int32_t;
typedef unsigned int uint32_t;
#define INT32_MAX 2147483647
#define INT32_MIN (-INT32_MAX - 1)
#define UINT32_MAX 4294967295U
typedef int int_least32_t;
typedef unsigned int uint_least32_t;
#define INT_LEAST32_MAX 2147483647
#define INT_LEAST32_MIN (-INT_LEAST32_MAX - 1)
#define UINT_LEAST32_MAX 4294967295U
typedef int int_fast32_t;
typedef unsigned int uint_fast32_t;
#define INT_FAST32_MAX 2147483647
#define INT_FAST32_MIN (-INT_FAST32_MAX - 1)
#define UINT_FAST32_MAX 4294967295U
#define INT32_C(x) x
#define UINT32_C(x) x##U
typedef long int64_t;
typedef unsigned long uint64_t;
#define INT64_MAX 9223372036854775807L
#define INT64_MIN (-INT64_MAX - 1)
#define UINT64_MAX 18446744073709551615UL
typedef long int_least64_t;
typedef unsigned long uint_least64_t;
#define INT_LEAST64_MAX 9223372036854775807L
#define INT_LEAST64_MIN (-INT_LEAST64_MAX - 1)
#define UINT_LEAST64_MAX 18446744073709551615UL
typedef long int_fast64_t;
typedef unsigned long uint_fast64_t;
#define INT_FAST64_MAX 9223372036854775807L
#define INT_FAST64_MIN (-INT_FAST64_MAX - 1)
#define UINT_FAST64_MAX 18446744073709551615UL
typedef long intmax_t;
typedef unsigned long uintmax_t;
#define INTMAX_MAX 9223372036854775807L
#define INTMAX_MIN (-INTMAX_MAX - 1)
#define UINTMAX_MAX 18446744073709551615UL
typedef long intptr_t;
typedef unsigned long uintptr_t;
#define INTPTR_MAX 9223372036854775807L
#define INTPTR_MIN (-INTPTR_MAX - 1)
#define UINTPTR_MAX 18446744073709551615UL
#define INT64_C(x) x##L
#define UINT64_C(x) x##UL
#define INTMAX_C(x) x##L
#define UINTMAX_C(x) x##UL
#define SIZE_MAX UINT64_MAX
#define PTRDIFF_MIN INT64_MIN
#define PTRDIFF_MAX INT64_MAX
#define SIG_ATOMIC_MAX INT32_MAX
#define SIG_ATOMIC_MIN INT32_MIN
#define WCHAR_MIN (-2147483647 - 1)
#define WCHAR_MAX 2147483647
#define WINT_MIN 0U
#define WINT_MAX UINT32_MAX
#endif
