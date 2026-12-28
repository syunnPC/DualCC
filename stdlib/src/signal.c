/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <signal.h>
extern void __dualcc_sigreturn(void);
typedef struct {
    __dc_handler fn;
    unsigned long flags;
    void (*restorer)(void);
    unsigned long mask;
} Action;
__dc_handler signal(int sig, __dc_handler fn) {
    Action act = {fn, DC_SA_RESTART | DC_SA_RESTORER, __dualcc_sigreturn, 0}, old;
    if (fn == SIG_ERR) {
        errno = DC_INVAL;
        return SIG_ERR;
    }
    return __dc_result(__dualcc_syscall("rt_sigaction", sig, &act, &old, sizeof act.mask)) < 0
               ? SIG_ERR
               : old.fn;
}
int raise(int sig) {
    long pid = __dualcc_syscall("getpid"), tid = __dualcc_syscall("gettid");
    return (int)__dc_result(__dualcc_syscall("tgkill", pid, tid, sig));
}
_Noreturn void abort(void) {
    unsigned long mask = 1UL << (SIGABRT - 1);
    __dualcc_syscall("rt_sigprocmask", DC_SIG_UNBLOCK, &mask, 0, sizeof mask);
    raise(SIGABRT);
    signal(SIGABRT, SIG_DFL);
    raise(SIGABRT);
    _Exit(128 + SIGABRT);
}
