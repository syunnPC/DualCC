/* SPDX-License-Identifier: Apache-2.0 */
#undef assert
#define static_assert _Static_assert
#ifdef NDEBUG
#define assert(x) ((void)0)
#else
_Noreturn void __dc_assert(const char *, const char *, int, const char *);
#define assert(x) ((x) ? (void)0 : __dc_assert(#x, __FILE__, __LINE__, __func__))
#endif
