/* SPDX-License-Identifier: Apache-2.0 */
struct Test {
    int x;
    union {
        long z;
        struct {
            unsigned a : 4;
            signed b : 8;
            unsigned : 0;
            unsigned c : 3;
        };
    };
    int m[3];
};
static struct Test t = {.x = 123, .a = 9, .b = -12, .c = 7, .m[1] = 42};
static int *p = &t.m[1];
static int rec(int x) {
    return x < 2 ? 1 : x * rec(x - 1);
}
static int (*f)(int) = rec;
static _Thread_local int total;
static int sw(int i) {
    switch (i) {
        case 1:
            total++;
            break;
        case 2:
            total += 2;
        case 3:
            total += 3;
            break;
        case 4:
            goto end;
        default:
            return -1;
    }
end:
    return total;
}
int main(int argc, char **argv) {
    if (argc != 1 || !argv[0] || argv[1])
        return 1;
    if (t.x != 123 || t.a != 9 || t.b != -12 || t.c != 7 || *p != 42)
        return 2;
    struct Test u = {.m = {1, 2, 3}, .b = -4, .c = 2};
    if (u.b++ != -4 || u.b != -3 || u.c != 2 || u.x != 0)
        return 3;
    u = (struct Test){.x = 3, .b = -80};
    if (++u.b != -79 || u.x != 3)
        return 4;
    char a[24000];
    a[23999] = -1;
    if (a[23999] != -1 || f(5) != 120)
        return 5;
    for (int j = 0; j < 5; j++) {
        if (!j)
            continue;
        sw(j);
    }
    if (total != 9)
        return 6;
    if (p - t.m != 1 || __dualcc_offsetof(struct Test, m[2]) != 24)
        return 7;
    if (__func__[0] != 'm')
        return 8;
    long x = __dualcc_syscall(9, 0, 4096, 3, 34, -1, 0);
    if ((unsigned long)x >= (unsigned long)-4095)
        return 9;
    *(long *)x = 42;
    if (*(long *)x != 42 || __dualcc_syscall(11, x, 4096) || __dualcc_syscall(39) <= 0)
        return 10;
    long dir = __dualcc_syscall("openat", -100, ".", 0200000, 0);
    if (dir < 0 || __dualcc_syscall("close", dir))
        return 12;
    if (__dualcc_syscall(1, 1, "ok\n", 3) != 3)
        return 11;
}
