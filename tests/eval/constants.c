/* SPDX-License-Identifier: Apache-2.0 */
_Static_assert((-5>>1)==-3 && -9%2==-1 && -9/2==-4,"signed");
_Static_assert((~0U+1U)==0&&((unsigned char)-1)==255,"modulo");
_Static_assert((1 ? 7 : 1/0)==7 && (0 && 1/0)==0 && (1||1/0),"short circuit");
_Static_assert((int)0x1.8p+3f==12 && (int)3.9L==3,"arithmetic");
_Static_assert((1ULL<<63)>0 && (1<<30)==1073741824,"shift");
int values[10];
int *p=values+4;
int *q=&values[3];
double f=0.25*2.0+1.0/4.0;
float tiny=0x1p-149f;
double neg=-0.0;
unsigned long u=(unsigned long)3.14159;
int h[5]={[3]=7,[1]=1,[3]=9};
