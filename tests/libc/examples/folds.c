/* SPDX-License-Identifier: Apache-2.0 */
#include <stddef.h>
#include <stdint.h>
uint32_t sum32(const uint32_t *v, size_t n, uint32_t acc) {
    for (size_t k = 0; k < n; k++) {
        acc += v[k];
    }
    return acc;
}
uint32_t mix5(const uint32_t *v, size_t n, uint32_t acc, uint32_t mask, uint32_t tail) {
    for (size_t k = 0; k < n; k++) {
        acc = (acc + v[k]) ^ mask;
    }
    return tail ^ acc;
}
uint32_t fold_then(const uint32_t *v, size_t n, uint32_t acc, uint32_t (*callback)(uint32_t)) {
    for (size_t k = 0; k < n; k++) {
        acc ^= v[k];
    }
    return callback(acc);
}
