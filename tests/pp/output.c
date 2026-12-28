/* SPDX-License-Identifier: Apache-2.0 */
#define A B
#define B A
#define S(x) #x
#define CON(a,b) a##b
#define M(x) x + M(x)
#define F(a) a
#define G F
A B M(3)
S("x" /* space */ + '\n')
G(9)
CON(>,=)
#line 88 "mapped.c"
__FILE__ __LINE__ __DATE__ __TIME__
