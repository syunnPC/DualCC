/* SPDX-License-Identifier: Apache-2.0 */
void D_memmove(unsigned char *dst, const unsigned char *src, unsigned long n) {
    if ((unsigned long)dst > (unsigned long)src) {
        while (n) {
            --n;
            dst[n] = src[n];
        }
    } else {
        for (unsigned long j = 0; j < n; j++) {
            dst[j] = src[j];
        }
    }
}
void D_memset(unsigned char *dst, unsigned char value, unsigned long n) {
    for (unsigned long j = 0; j < n; j++) {
        dst[j] = value;
    }
}
