/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>
uint32_t bit_width32(uint32_t);
uint32_t byte_width32(uint32_t);
int main(void) {
    if (bit_width32(0) || byte_width32(0)) {
        return 1;
    }
    for (unsigned k = 0; k < 32; k++) {
        if (bit_width32(1u << k) != k + 1 || byte_width32(1u << k) != 1 + k / 8) {
            return 2;
        }
    }
    return 0;
}
