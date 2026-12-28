/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DC_INTERNAL_H
#define DC_INTERNAL_H
#include <stddef.h>
#include <stdint.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <stdarg.h>
#include <wchar.h>
#include <fenv.h>
#define DC_MB_INCOMPLETE ((size_t)-2)
#ifdef __DC_ANALYSIS
long __dualcc_syscall(const char *, ...);
_Noreturn void __dualcc_halt(int);
_Noreturn void __dualcc_longjmp(void *, int);
int __dualcc_fenv(int, int);
#endif
extern unsigned long __dc_page, __dc_random;
extern char **__dc_env;
void __dc_streams(void);
void __dc_closeall(void);
void __dc_start(unsigned long *);
long __dc_result(long);
size_t __dc_decode(unsigned *, const char *, size_t, mbstate_t *, size_t);
size_t __dc_encode(char *, unsigned, mbstate_t *, size_t);
enum {
    DC_NOENT = 2,
    DC_INTR = 4,
    DC_IO = 5,
    DC_BADF = 9,
    DC_NOMEM = 12,
    DC_EXIST = 17,
    DC_ISDIR = 21,
    DC_INVAL = EINVAL,
    DC_OVERFLOW = EOVERFLOW,
    DC_AT_FDCWD = -100,
    DC_AT_REMOVEDIR = 0x200,
    DC_F_GETFL = 3,
    DC_F_SETFL = 4,
    DC_O_RDONLY = 0,
    DC_O_WRONLY = 1,
    DC_O_RDWR = 2,
    DC_O_ACCMODE = 3,
    DC_O_CREAT = 0x40,
    DC_O_EXCL = 0x80,
    DC_O_TRUNC = 0x200,
    DC_O_APPEND = 0x400,
    DC_O_DIRECTORY = 0x10000,
    DC_O_PATH = 0x200000,
    DC_TCGETS = 0x5401,
    DC_PROT_READ = 1,
    DC_PROT_WRITE = 2,
    DC_PROT_RW = DC_PROT_READ | DC_PROT_WRITE,
    DC_MAP_PRIVATE = 2,
    DC_MAP_ANONYMOUS = 0x20,
    DC_MAP_PRIVATE_ANON = DC_MAP_PRIVATE | DC_MAP_ANONYMOUS,
    DC_SA_RESTART = 0x10000000,
    DC_SA_RESTORER = 0x04000000,
    DC_SIGCHLD = 17,
    DC_SIGQUIT = 3,
    DC_SIG_BLOCK = 0,
    DC_SIG_UNBLOCK = 1,
    DC_SIG_SETMASK = 2,
    DC_AT_PAGESZ = 6,
    DC_AT_RANDOM = 25,
    DC_CLOCK_REALTIME = 0,
    DC_CLOCK_PROCESS_CPUTIME_ID = 2,
    DC_X_OK = 1,
    DC_MAX_ERRNO = 4095,
    DC_DEFAULT_PAGE = 4096,
    DC_TMP_ATTEMPTS = 256
};
#endif
