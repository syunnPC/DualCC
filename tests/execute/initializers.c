/* SPDX-License-Identifier: Apache-2.0 */
struct Sub {
    int i;
    unsigned char b[4];
};
struct Outer {
    int k;
    struct {
        int y;
        struct Sub arr[3];
    };
    union {
        long l;
        double f;
    };
};
_Static_assert(__dualcc_offsetof(struct Outer, arr[1].b[2]) == 22, "designator");
static int array[5] = {[3] = 9, [1] = 5, [3] = 7};
static int *tail = array + 4;
static struct Outer global = {.arr[1].b = {4, 5, 6, 7}, .arr[2].i = 3, .l = 19};
static int count(void) {
    static int x = 4;
    return ++x;
}
static int *ptr = &(int){29};
static char buf[8] = "test";
static const char *s = "example" + 2;
int main(void) {
    if (tail[-1] != 7 || array[1] != 5 || *ptr != 29 || s[1] != 'm' || buf[4])
        return 1;
    struct Outer o = {
        .arr[0].b[1] = 3, .arr[0].i = 42, .arr[1].b = {4, 5, 6}, .arr[1].b[0] = 9, .y = 7};
    if (o.k || o.arr[1].b[3] || o.arr[0].i != 42 || o.arr[1].b[0] != 9 || o.y != 7)
        return 2;
    if (global.arr[1].b[2] != 6 || global.arr[2].i != 3 || global.l != 19)
        return 3;
    char short_string[3] = "abc", str[9] = "cat";
    if (short_string[2] != 'c' || str[2] != 't' || str[8])
        return 4;
    if (count() != 5 || count() != 6)
        return 5;
    volatile int i = 1;
    int k = (i++, i += 4, i);
    if (k != 6 || i != 6)
        return 6;
    return 0;
}
