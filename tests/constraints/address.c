/* SPDX-License-Identifier: Apache-2.0 */
int f(void){int n; static int *p=&n; return *p;}
