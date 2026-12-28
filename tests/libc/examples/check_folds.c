/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>
#include <stddef.h>
uint32_t sum32(const uint32_t *, size_t, uint32_t);
uint32_t mix5(const uint32_t *, size_t, uint32_t, uint32_t, uint32_t);
uint32_t fold_then(const uint32_t *, size_t, uint32_t, uint32_t (*)(uint32_t));
static uint32_t twice(uint32_t x) {
    return x + x;
}
int main(void) {
    uint32_t a[] = {1, 2, 4};
    return sum32(a, 3, 5) != 12 || fold_then(a, 3, 8, twice) != 30 || mix5(a, 3, 1, 2, 4) != 2;
}
