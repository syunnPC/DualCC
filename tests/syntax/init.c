/* SPDX-License-Identifier: Apache-2.0 */
struct Nested {int a[3]; long b;};
struct Outer {struct Nested n[2]; union {int i; double d;};};
struct Outer a = {.n[1].a[1] = 5, 6, 7, .i=1, .d=2.0, .n[0].b=4};
struct Nested b[] = {1,2,3,4,5,6,7,8};
_Static_assert(sizeof b == 48, "brace elision");
int matrix[][3] = { [3][1]=5, 7, [1]={4,5}, [3][1]=9 };
_Static_assert(sizeof matrix==48,"designators");
char a1[2] = "ab";
signed char a2[] = {"ab"};
int a3[] = L"x" "yz";
unsigned short a4[] = u"\U0001f600";
unsigned a5[] = U"x";
int *address = &matrix[2][1];
long *member = &a.n[1].b;
char *text = "abc"+2;
int fn(int x) {return x;}
int (*func)(int)=fn;
int *literal = (int[]){1,2,3};
struct Outer local(void) {
    struct Outer m=a;
    struct Outer n={.n[1]=b[0],.i=9};
    n.n[0] = (struct Nested){.b=1};
    return m.i ? n : m;
}
