/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
int main(void);
int __dualcc_crt_start(unsigned long *sp) {
    __dc_start(sp);
    exit(main());
}
