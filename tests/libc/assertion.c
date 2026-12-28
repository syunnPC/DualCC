/* SPDX-License-Identifier: Apache-2.0 */
#include <assert.h>
#include <signal.h>
#include <stdlib.h>
static void stop(int sig) {
    _Exit(sig == SIGABRT ? 0 : 2);
}
int main(void) {
    if (signal(SIGABRT, stop) == SIG_ERR) {
        return 1;
    }
    int value = 0;
    assert(value != 0);
    return 3;
}
