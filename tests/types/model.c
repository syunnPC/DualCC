/* SPDX-License-Identifier: Apache-2.0 */
#define IS(X,T) _Generic((X), T:1,default:0)
#define OFFSET(T,m) ((unsigned long)&((T*)0)->m)
_Static_assert(sizeof(_Bool)==1&&sizeof(char)==1&&(char)-1<0,"char");
_Static_assert(sizeof(short)==2&&sizeof(int)==4&&sizeof(long)==8&&sizeof(long long)==8,"integer");
_Static_assert(sizeof(void*)==8&&sizeof(float)==4&&sizeof(double)==8&&sizeof(long double)==8,"scalar");
_Static_assert(_Alignof(long)==8&&_Alignof(int)==4&&_Alignof(short)==2,"alignment");
_Static_assert(IS(0xffffffff,unsigned int)&&IS(2147483648,long)&&IS(1LL,long long),"rank");
_Static_assert(IS(18446744073709551615u,unsigned long)&&IS(0xffffffffffffffffLL,unsigned long long),"unsigned");
_Static_assert(IS(1.0L,long double)&&IS(1.0f,float)&&IS(0x1p0,double),"fp");
_Static_assert(IS(1L+1U,long)&&IS(1LL+1UL,unsigned long long),"conversions");
_Static_assert(IS((unsigned char)1+(short)1,int),"promotion");
struct A {char a; int b; short c;};
_Static_assert(OFFSET(struct A,b)==4&&OFFSET(struct A,c)==8&&sizeof(struct A)==12,"padding");
struct B {unsigned a:3; signed b:4; unsigned :0; unsigned c:31; unsigned d:2; char z;};
_Static_assert(OFFSET(struct B,z)==12&&sizeof(struct B)==16,"bits");
_Static_assert(IS(+((struct B*)0)->a,int),"bitfield promotion");
struct C {char c; union { long a; struct { int b; int d; }; }; char tail[];};
_Static_assert(OFFSET(struct C,b)==8&&OFFSET(struct C,d)==12&&OFFSET(struct C,tail)==16,"anonymous");
typedef struct { _Alignas(16) long x; _Static_assert(1,"ok"); } max_align_t;
_Static_assert(_Alignof(max_align_t)==16&&sizeof(max_align_t)==16,"max align");
_Alignas(max_align_t) static int aligned;
extern int arr[];
int arr[5];
extern int arr[];
_Static_assert(sizeof arr==20,"composite");
enum E { NEG=-5, VALUE=1<<3, AFTER, };
_Static_assert(sizeof(enum E)==4 && AFTER==9 && NEG==-5,"enum");
_Static_assert(IS((enum E)0,int),"enum compatibility");
const int v=1;
_Static_assert(IS(v,int)&&IS(arr,int*),"decay");
_Static_assert(_Generic((0 / 0), int: 1, default: 0/0),"unevaluated");
int choose(int x){
    _Generic(x,int:x,default:v)=2;
    _Static_assert(sizeof(x++)==4,"unevaluated");
    return x;
}
