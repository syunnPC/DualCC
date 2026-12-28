#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
cat >build/localoff.c <<'SRC'
/* SPDX-License-Identifier: Apache-2.0 */
int main(void) {
    _Alignas(64) char a[9];
    return (unsigned long)a % 64 != 7;
}
SRC
"${DUALCC:-build/dualcc}" -c build/localoff.c -o build/localoff.dco
sed '/"local"/s/"0000000000000000"/"0000000000000007"/' build/localoff.dco >build/offset.dco
grep -q '"local",.*"0000000000000007"' build/offset.dco
