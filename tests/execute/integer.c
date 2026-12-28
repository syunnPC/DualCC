/* SPDX-License-Identifier: Apache-2.0 */
static int calls;
static int *once(int *p) {
    calls++;
    return p;
}
static int old(int, double);
static int old(a, b) signed char a;
float b;
{
    return a + (int)b;
}
static int direct(int x) {
    return x * 3;
}
int main(void) {
    signed char c = -121;
    unsigned char u = 253;
    short h = -30001;
    unsigned short k = 60001;
    int s = -123456781;
    unsigned w = 0xf1234567u;
    long l = -0x100000001L;
    unsigned long z = 0xfedcba9876543210ul;
    if (c / 7 != -17 || c % 7 != -2 || u * 9 != 2277 || h >> 4 != -1876 || k % 8 != 1)
        return 1;
    if (s / 17 != -7262163 || s % 17 != -10 || w >> 28 != 15 || (w & 255) != 103)
        return 2;
    if (l / 3 != -1431655765 || l % 3 != -2 || l >> 32 != -2 || (z << 32) != 0x7654321000000000ul)
        return 3;
    if (z / 0x100000000ul != 0xfedcba98 || z % 0x100000000ul != 0x76543210)
        return 4;
    if (~(w ^ 0x01234567u) != 0x0fffffffu || ((s & 63) | 128) != 179)
        return 5;
    if ((signed char)z != 16 || (short)-1 != (long)-1 || (unsigned)(int)l != 0xffffffffu)
        return 6;
    int n = 3, *p = &n;
    *once(p) += 4;
    if (calls != 1 || n != 7 || (0 && ++n) || !(1 || ++n) || n != 7)
        return 7;
    int (*fp)(int) = direct;
    if ((n == 7 ? fp(n) : ++n) != 21 || n != 7)
        return 8;
    int data[4] = {1, 2, 3, 4};
    p = data;
    if (*p++ != 1 || *++p != 3 || p - data != 2)
        return 9;
    n = 0;
    do {
        ++n;
        if (n == 2)
            continue;
    } while (n < 5);
    while (n > 0) {
        if (--n == 1)
            break;
    }
    if (n != 1 || old(-5, 3.f) != -2)
        return 10;
    return 0;
}
