/* SPDX-License-Identifier: Apache-2.0 */
typedef int T;
typedef int (*Factory(char))(double);
int (*(*factory(int x))(char))(double);
int apply(int (*fn)(double), double x) { return (*fn)(x); }
int consume(int a[static restrict 4], const int b[const 2][3], int fn(int), ...);
int sum(int count, ...);
int old(a, b) int a; register char b; { return a + b; }
int old(int, int);
int use(T x) {
    _Static_assert(sizeof(__func__) == 4, "func");
    int (*fp)(double) = factory(x)('a');
    int y = apply(fp, 1.0);
    { T T = 3; y += T; }
    T z = old(x, 0);
    int (*matrix)[3] = (int [][3]){{1,2,3},{4,5,6}};
    return sum(3, (float)y, (char)z, matrix[1][2]);
}
_Static_assert(sizeof(int (*(*)(int))(char)) == 8, "abstract pointer");
_Static_assert(sizeof(int (*)[2][3]) == 8, "matrix pointer");
static inline int step(int x) { return x+1; }
extern inline int inc(int x) { return step(x); }
_Thread_local int state;
_Noreturn void spin(void) { for (;;) {} }
typedef void Nothing;
int none(Nothing){return 1;}
int test_void_ptr(void *a, long bits){return &*a == (void*)bits;}
