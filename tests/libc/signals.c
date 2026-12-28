/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <setjmp.h>
#include <signal.h>
static jmp_buf env;
static volatile sig_atomic_t caught;
static void handler(int sig) {
    caught = sig;
}
static void jump(int n) {
    if (n > 0) {
        jump(n - 1);
    } else {
        longjmp(env, 0);
    }
}
int main(void) {
    switch (setjmp(env)) {
        case 0:
            jump(3);
            return 1;
        case 1:
            break;
        default:
            return 2;
    }
    int signals[] = {SIGTERM, SIGINT, SIGABRT, SIGFPE, SIGILL, SIGSEGV};
    for (size_t i = 0; i < sizeof signals / sizeof signals[0]; i++) {
        int s = signals[i];
        CHECK(signal(s, handler) != SIG_ERR);
        caught = 0;
        CHECK(raise(s) == 0 && caught == s);
        caught = 0;
        CHECK(raise(s) == 0 && caught == s);
        CHECK(signal(s, SIG_IGN) == handler);
        caught = 0;
        CHECK(!raise(s) && !caught);
        CHECK(signal(s, SIG_DFL) == SIG_IGN);
    }
    return 0;
}
