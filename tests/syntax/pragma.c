/* SPDX-License-Identifier: Apache-2.0 */
#pragma STDC FENV_ACCESS ON
int outer;
void f(void){
    _Pragma("STDC FENV_ACCESS OFF")
    int local;
    {
        #pragma STDC FP_CONTRACT ON
        int inner;
    }
    int after;
}
int last;
