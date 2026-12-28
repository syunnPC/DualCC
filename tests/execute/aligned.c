/* SPDX-License-Identifier: Apache-2.0 */
#include <stdint.h>

_Alignas(32) int g32 = 32;
_Alignas(64) int g64;
_Alignas(256) const int g256 = 256;
_Alignas(4096) int g4096 = 4096;
_Alignas(65536) char g65536;
struct Pair {
    _Alignas(64) int x;
    int y;
};
static int inspect(struct Pair p) {
    return (uintptr_t)&p % 64 || p.x != 123 || p.y != 456;
}
static int check(int depth) {
    _Alignas(32) char a[17] = {3};
    _Alignas(64) int b = 7;
    _Alignas(256) char c[257] = {4};
    _Alignas(4096) int d = 19;
    _Alignas(65536) char e = 23;
    struct Pair p = {123, 456};
    if ((uintptr_t)a % 32 || (uintptr_t)&b % 64 || (uintptr_t)c % 256 || (uintptr_t)&d % 4096 ||
        (uintptr_t)&e % 65536 || inspect(p)) {
        return 1;
    }
    a[16] = 5;
    c[256] = 6;
    if (depth && check(depth - 1)) {
        return 2;
    }
    return a[0] != 3 || a[16] != 5 || b != 7 || c[0] != 4 || c[256] != 6 || d != 19 || e != 23;
}
int main(void) {
    return (uintptr_t)&g32 % 32 || (uintptr_t)&g64 % 64 || (uintptr_t)&g256 % 256 ||
           (uintptr_t)&g4096 % 4096 || (uintptr_t)&g65536 % 65536 || g32 != 32 || g64 ||
           g256 != 256 || g4096 != 4096 || g65536 || check(3);
}
