/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _DUALCC_SIGNAL_H
#define _DUALCC_SIGNAL_H
typedef int sig_atomic_t;
typedef void (*__dc_handler)(int);
#define SIG_DFL ((__dc_handler)0)
#define SIG_IGN ((__dc_handler)1)
#define SIG_ERR ((__dc_handler) - 1)
#define SIGINT 2
#define SIGILL 4
#define SIGABRT 6
#define SIGFPE 8
#define SIGSEGV 11
#define SIGTERM 15
__dc_handler signal(int, __dc_handler);
int raise(int);
#endif
