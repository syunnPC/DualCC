/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>
uint32_t bit_width32(uint32_t x) {
    return x ? 1 + bit_width32(x >> 1) : 0;
}
uint32_t byte_width32(uint32_t x) {
    return (7 + bit_width32(x)) / 8;
}
