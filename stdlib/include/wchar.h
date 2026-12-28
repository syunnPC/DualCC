/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_WCHAR_H
#define _DUALCC_WCHAR_H
typedef int wchar_t;
typedef unsigned long size_t;
typedef unsigned wint_t;
#define WEOF 4294967295U
#define NULL ((void *)0)
#ifndef __DC_MB
#define __DC_MB
typedef struct {
    unsigned __code, __need, __min, __surrogate;
} mbstate_t;
#endif
#ifndef __DC_VA
#define __DC_VA
typedef struct {
    unsigned char *__stack, *__gp_end, *__fp_end;
    int __gp, __fp;
} __dc_va[1];
#endif
struct tm;
struct __dc_file;
#define WCHAR_MIN (-2147483647 - 1)
#define WCHAR_MAX 2147483647
wint_t fgetwc(struct __dc_file *);
wchar_t *fgetws(wchar_t *restrict, int, struct __dc_file *restrict);
wint_t fputwc(wchar_t, struct __dc_file *);
int fputws(const wchar_t *restrict, struct __dc_file *restrict);
int fwide(struct __dc_file *, int);
wint_t getwc(struct __dc_file *);
wint_t getwchar(void);
wint_t putwc(wchar_t, struct __dc_file *);
wint_t putwchar(wchar_t);
wint_t ungetwc(wint_t, struct __dc_file *);
size_t wcsftime(wchar_t *restrict, size_t, const wchar_t *restrict, const struct tm *restrict);
wint_t btowc(int);
int wctob(wint_t);
int mbsinit(const mbstate_t *);
size_t mbrlen(const char *restrict, size_t, mbstate_t *restrict);
size_t mbrtowc(wchar_t *restrict, const char *restrict, size_t, mbstate_t *restrict);
size_t wcrtomb(char *restrict, wchar_t, mbstate_t *restrict);
size_t mbsrtowcs(wchar_t *restrict, const char **restrict, size_t, mbstate_t *restrict);
size_t wcsrtombs(char *restrict, const wchar_t **restrict, size_t, mbstate_t *restrict);
wchar_t *wmemcpy(wchar_t *restrict, const wchar_t *restrict, size_t);
wchar_t *wmemmove(wchar_t *, const wchar_t *, size_t);
wchar_t *wmemset(wchar_t *, wchar_t, size_t);
wchar_t *wmemchr(const wchar_t *, wchar_t, size_t);
int wmemcmp(const wchar_t *, const wchar_t *, size_t);
wchar_t *wcscpy(wchar_t *restrict, const wchar_t *restrict);
wchar_t *wcsncpy(wchar_t *restrict, const wchar_t *restrict, size_t);
wchar_t *wcscat(wchar_t *restrict, const wchar_t *restrict);
wchar_t *wcsncat(wchar_t *restrict, const wchar_t *restrict, size_t);
int wcscmp(const wchar_t *, const wchar_t *);
int wcscoll(const wchar_t *, const wchar_t *);
int wcsncmp(const wchar_t *, const wchar_t *, size_t);
size_t wcsxfrm(wchar_t *restrict, const wchar_t *restrict, size_t);
wchar_t *wcschr(const wchar_t *, wchar_t);
size_t wcscspn(const wchar_t *, const wchar_t *);
wchar_t *wcspbrk(const wchar_t *, const wchar_t *);
wchar_t *wcsrchr(const wchar_t *, wchar_t);
size_t wcsspn(const wchar_t *, const wchar_t *);
wchar_t *wcsstr(const wchar_t *, const wchar_t *);
wchar_t *wcstok(wchar_t *restrict, const wchar_t *restrict, wchar_t **restrict);
size_t wcslen(const wchar_t *);
double wcstod(const wchar_t *restrict, wchar_t **restrict);
float wcstof(const wchar_t *restrict, wchar_t **restrict);
long double wcstold(const wchar_t *restrict, wchar_t **restrict);
long wcstol(const wchar_t *restrict, wchar_t **restrict, int);
long long wcstoll(const wchar_t *restrict, wchar_t **restrict, int);
unsigned long wcstoul(const wchar_t *restrict, wchar_t **restrict, int);
unsigned long long wcstoull(const wchar_t *restrict, wchar_t **restrict, int);
int wprintf(const wchar_t *restrict, ...);
int vwprintf(const wchar_t *restrict, __dc_va);
int fwprintf(struct __dc_file *restrict, const wchar_t *restrict, ...);
int vfwprintf(struct __dc_file *restrict, const wchar_t *restrict, __dc_va);
int swprintf(wchar_t *restrict, size_t, const wchar_t *restrict, ...);
int vswprintf(wchar_t *restrict, size_t, const wchar_t *restrict, __dc_va);
int wscanf(const wchar_t *restrict, ...);
int vwscanf(const wchar_t *restrict, __dc_va);
int fwscanf(struct __dc_file *restrict, const wchar_t *restrict, ...);
int vfwscanf(struct __dc_file *restrict, const wchar_t *restrict, __dc_va);
int swscanf(const wchar_t *restrict, const wchar_t *restrict, ...);
int vswscanf(const wchar_t *restrict, const wchar_t *restrict, __dc_va);
#endif
