/* SPDX-License-Identifier: Apache-2.0 */
int puts(const char *);
static const char *s = "Windows";
static int fact(int x) {
    return x > 1 ? x * fact(x - 1) : 1;
}
int main(void) {
    puts(s);
    return fact(4);
}
