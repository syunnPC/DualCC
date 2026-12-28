/* SPDX-License-Identifier: Apache-2.0 */
int common;
static int value = 3;
int local(void) {
    return value + common;
}
extern int right(int);
int main(void) {
    common = 4;
    return local() != 7 || right(3) != 14;
}
