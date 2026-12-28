/* SPDX-License-Identifier: Apache-2.0 */
#include <stdio.h>
#include <stdint.h>
static int add(int a, int b) {
    return a + b;
}
static uint32_t mix(uint32_t a, uint32_t b) {
    return (a + b) ^ 3u;
}
int main(void) {
    printf("add=%d\nmix=%u\n", add(17, 25), mix(21, 21));
    return 0;
}
