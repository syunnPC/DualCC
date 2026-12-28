/* SPDX-License-Identifier: Apache-2.0 */
#define CAT(a,b) a ## b
#define STR(a) #a
#define EXPAND(a) STR(a)
#define ADD(a,b) ((a)+(b))
#define F ADD
#define CALL(fn,...) fn(__VA_ARGS__)
#define E()
#define PASTE3(a,b,c) a ## b ## c
#define A B
#define B A
#define VALUE 19
#define VALUE 19
int CAT(,left) = 1;
int CAT(right,) = 2;
int PASTE3(va,,r) = 3;
int PASTE3(,,tail) = 4;
int CAT(,) both = 5;
int A = 0;
_Static_assert(CALL(F, (1+2), ADD(3,4)) == 10, "variadic");
_Static_assert(sizeof(STR(a   + /* whitespace in a stringified argument */ b)) == 6, "space");
_Static_assert(sizeof(EXPAND(VALUE)) == 3, "prescan");
_Static_assert(1 E() + 1 == 2, "empty");
_Static_assert(CAT(0x,FF) == 255, "hex");
_Static_assert(F
(10,
2)==12, "multiline");
_Pragma("STDC FP_CONTRACT ON")
#define PRAGMA(x) _Pragma(#x)
PRAGMA(STDC FENV_ACCESS ON)
#pragma STDC CX_LIMITED_RANGE DEFAULT
#undef VALUE
#
#if defined(VALUE) || !defined __STDC__ || MISSING
#error bad macro state
#elif (1 || 0/0) && !(0 && (1/0)) && ('\n' == 10) && (1 ? 10 : 9/0) == 10
int yes;
#else
#error condition
#endif
#if (0xffffffffffffffffULL < 0) || (-1 < 1U) || ((-9 / 2) != -4) || ((-9 % 2) != -1)
#error integer rules
#endif
#if __STDC_VERSION__ != 201112L || !__STDC_HOSTED__ || !__STDC_NO_ATOMICS__ || !__STDC_NO_VLA__ || !__STDC_NO_COMPLEX__ || !__STDC_NO_THREADS__ || !__STDC_UTF_16__ || !__STDC_UTF_32__
#error missing feature indicators
#endif
#line 321 "logical.c"
_Static_assert(__LINE__ == 321 && sizeof(__FILE__) == 10, "line");
_Static_assert(sizeof(__DATE__) == 12 && sizeof(__TIME__) == 9, "time");
#define MULTILINE 1 /* inter-token
                         whitespace */ + 2
_Static_assert(MULTILINE == 3,"comment");
