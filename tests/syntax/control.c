/* SPDX-License-Identifier: Apache-2.0 */
int f(int x) {
    int sum=0;
    goto enter;
    again: ++x;
    enter: for(int i=0;i<5;i++) {
        if (i==1) continue;
        switch (x+i) {
            case -2: sum++; break;
            case 1+1: sum--; continue;
            default: if(x) sum+=i; else sum-=i;
        }
    }
    int k=1;
    while(k++<3) sum *= 2;
    do { sum/=3; if(sum<0) break; } while (sum>2);
    if(x<0) goto again;
    for(k=0;k<2;++k) ;
    sum%=3; sum<<=1; sum>>=1; sum&=2; sum^=3; sum|=4;
    int *p=&sum; (*p)++; --*p;
    return (void)x, *p ? ~sum : !k;
}
