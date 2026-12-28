/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <signal.h>
char *getenv(const char *s) {
    size_t n = strlen(s);
    if (!n || strchr(s, '=')) {
        return NULL;
    }
    for (char **p = __dc_env; *p; p++) {
        if (!strncmp(*p, s, n) && (*p)[n] == '=') {
            return *p + n + 1;
        }
    }
    return NULL;
}
int system(const char *cmd) {
    if (!cmd) {
        return __dualcc_syscall("faccessat", DC_AT_FDCWD, "/bin/sh", DC_X_OK) == 0;
    }
    unsigned long block = 1UL << (DC_SIGCHLD - 1), old;
    if (__dc_result(__dualcc_syscall("rt_sigprocmask", DC_SIG_BLOCK, &block, &old, sizeof block)) <
        0) {
        return -1;
    }
    __dc_handler intr = signal(SIGINT, SIG_IGN), quit = signal(DC_SIGQUIT, SIG_IGN);
    long pid = __dualcc_syscall("clone", DC_SIGCHLD, 0, 0, 0, 0);
    if (pid == 0) {
        if (intr != SIG_IGN) {
            signal(SIGINT, SIG_DFL);
        }
        if (quit != SIG_IGN) {
            signal(DC_SIGQUIT, SIG_DFL);
        }
        __dualcc_syscall("rt_sigprocmask", DC_SIG_SETMASK, &old, 0, sizeof old);
        const char *av[] = {"sh", "-c", cmd, NULL};
        __dualcc_syscall("execve", "/bin/sh", av, __dc_env);
        _Exit(127);
    }
    int status = -1;
    long r = pid;
    if (pid > 0) {
        do {
            r = __dualcc_syscall("wait4", pid, &status, 0, 0);
        } while (r == -DC_INTR);
    }
    signal(SIGINT, intr);
    signal(DC_SIGQUIT, quit);
    __dualcc_syscall("rt_sigprocmask", DC_SIG_SETMASK, &old, 0, sizeof old);
    return __dc_result(r) < 0 ? -1 : status;
}
