/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_STDLIB_H
#define _DUALCC_STDLIB_H
typedef unsigned long size_t;
#define NULL ((void *)0)
typedef int wchar_t;
#define EXIT_SUCCESS 0
#define EXIT_FAILURE 1
#define RAND_MAX 2147483647
#define MB_CUR_MAX (__dc_mb_max())
size_t __dc_mb_max(void);
char *__dc_getcwd(char *, size_t);
int __dc_mkdir(const char *);
int __dc_executable(const char *);
double atof(const char *);
int atoi(const char *);
long atol(const char *);
long long atoll(const char *);
int rand(void);
void srand(unsigned);
void *aligned_alloc(size_t, size_t);
void *calloc(size_t, size_t);
void free(void *);
void *malloc(size_t);
void *realloc(void *, size_t);
_Noreturn void abort(void);
int atexit(void (*)(void));
int at_quick_exit(void (*)(void));
_Noreturn void exit(int);
_Noreturn void _Exit(int);
_Noreturn void quick_exit(int);
char *getenv(const char *);
int system(const char *);
void *bsearch(const void *, const void *, size_t, size_t, int (*)(const void *, const void *));
void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
int mblen(const char *, size_t);
int mbtowc(wchar_t *restrict, const char *restrict, size_t);
int wctomb(char *, wchar_t);
size_t mbstowcs(wchar_t *restrict, const char *restrict, size_t);
size_t wcstombs(char *restrict, const wchar_t *restrict, size_t);
typedef struct {
    int quot, rem;
} div_t;
int abs(int);
div_t div(int, int);
typedef struct {
    long quot, rem;
} ldiv_t;
long labs(long);
ldiv_t ldiv(long, long);
typedef struct {
    long long quot, rem;
} lldiv_t;
long long llabs(long long);
lldiv_t lldiv(long long, long long);
double strtod(const char *restrict, char **restrict);
float strtof(const char *restrict, char **restrict);
long double strtold(const char *restrict, char **restrict);
long strtol(const char *restrict, char **restrict, int);
long long strtoll(const char *restrict, char **restrict, int);
unsigned long strtoul(const char *restrict, char **restrict, int);
unsigned long long strtoull(const char *restrict, char **restrict, int);
#endif
