/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>
uint32_t byte_width32(uint32_t);
int main(void) {
    return (int)byte_width32(0x10000);
}
