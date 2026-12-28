/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"
#include <stdlib.h>

static void constants(Context *ctx) {
    unsigned char data[128] = {0};
    Code c = {.c = ctx, .text = data, .output = true, .limit = sizeof data};
    uint64_t value = UINT64_C(0xfedcba9876543210);
    k(&c, value);
    if (c.pc != 100) {
        fail(ctx, NULL, "invalid constant width");
    }
    for (size_t j = 0; j < 8; j++) {
        if (data[10 + 8 * j] != (unsigned char)(value >> (56 - j * 8))) {
            fail(ctx, NULL, "invalid Kx byte");
        }
    }
    for (size_t j = 0; j < 4; j++) {
        uint64_t word = get_le(data + 72 + 8 * j, 4);
        if (((word >> 5) & 65535) != ((value >> (16 * j)) & 65535)) {
            fail(ctx, NULL, "invalid Ka chunk");
        }
    }
}
static void windows_arguments(Context *ctx) {
    Cursor s = {.c = ctx, .windows = true, .arm = true, .variadic = true};
    IRType pair = {.code = "struct", .size = 16, .align = 16};
    Arg a;
    for (int j = 0; j < 9; j++) {
        classify(&s, &a, i64, false);
    }
    classify(&s, &a, &pair, false);
    if (a.count != 2 || a.lane[0].bank != STACK || a.lane[0].index != 16 ||
        a.lane[1].bank != STACK || a.lane[1].index != 24 || s.stack != 32) {
        fail(ctx, NULL, "misaligned Windows ARM64 variadic aggregate");
    }
}
static int run(const char *path, const char *target) {
    Context *c = context_create();
    if (setjmp(c->abort)) {
        context_destroy(c);
        return 1;
    }
    constants(c);
    windows_arguments(c);
    Bytes in = read_file(c, path);
    Module *m = ir_read(c, in, target);
    Bytes out = ir_dump(m);
    int status = in.len != out.len || memcmp(in.data, out.data, in.len);
    context_destroy(c);
    return status;
}
int main(int argc, char **argv) {
    if (argc != 3) {
        return EXIT_FAILURE;
    }
    return run(argv[1], argv[2]);
}
