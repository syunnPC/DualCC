/* SPDX-License-Identifier: Apache-2.0 */
_Alignas(4096) int aligned = 1;
_Alignas(4096) int zero;
int main(void) {
    _Alignas(8192) int local = aligned;
    return (unsigned long)&aligned % 4096 || (unsigned long)&zero % 4096 ||
           (unsigned long)&local % 8192 || local != 1;
}
