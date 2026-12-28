/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
uint32_t byte_width32(uint32_t);
uint32_t sum32(const uint32_t *, size_t, uint32_t);
int main(void) {
    uint32_t parts[] = {1, 65535};
    puts("Shared machine code");
    printf("bytes=%u\n", byte_width32(sum32(parts, 2, 0)));
    return 0;
}
