/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/base.h"
void put_bytes(Context *c, Bytes *b, const void *data, size_t n) {
    size_t end = add_size(c, b->len, n);
    if (end > b->cap) {
        size_t cap = b->cap ? mul_size(c, b->cap, 2) : 32;
        if (cap < end) {
            cap = end;
        }
        unsigned char *p = alloc_array(c, cap, 1);
        if (b->len) {
            memcpy(p, b->data, b->len);
        }
        b->data = p;
        b->cap = cap;
    }
    if (n) {
        memcpy(b->data + b->len, data, n);
    }
    b->len = end;
}
void put_le(Context *c, Bytes *b, uint64_t value, size_t width) {
    for (size_t i = 0; i < width; i++) {
        unsigned char x = (unsigned char)value;
        put_bytes(c, b, &x, 1);
        value >>= 8;
    }
}
char *finish(Context *c, Bytes *b) {
    put_le(c, b, 0, 1);
    return (char *)b->data;
}
