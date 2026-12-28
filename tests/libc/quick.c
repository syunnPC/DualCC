/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
static void normal(void) {
    _Exit(1);
}
static void last(void) {
    fputs("last\n", stdout);
    fflush(stdout);
}
static void first(void) {
    fputs("first\n", stdout);
}
int main(void) {
    CHECK(!atexit(normal) && !at_quick_exit(last) && !at_quick_exit(first));
    quick_exit(0);
}
