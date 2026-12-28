/* SPDX-License-Identifier: Apache-2.0 */
typedef void (*Handler)(int);
extern void __dualcc_sigreturn(void);
struct Action {
    Handler handler;
    unsigned long flags;
    void (*restorer)(void);
    unsigned long mask;
};
static volatile int received;
static void on_signal(int sig) {
    received = sig;
}
int main(void) {
    struct Action action = {on_signal, 0x04000000, __dualcc_sigreturn, 0};
    if (__dualcc_syscall(13, 10, &action, 0, 8))
        return 1;
    if (__dualcc_syscall(234, __dualcc_syscall(39), __dualcc_syscall(186), 10))
        return 2;
    return received != 10;
}
