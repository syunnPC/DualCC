/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
static int greet(const char *message) {
    return puts(message) < 0;
}
int main(void) {
    return greet("Hello, Linux!");
}
