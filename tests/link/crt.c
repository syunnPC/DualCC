/* SPDX-License-Identifier: Apache-2.0 */
int main(void) {
    return 19;
}
int __dualcc_crt_start(unsigned long *sp) {
    char **argv = (char **)(sp + 1);
    return *sp == 1 && argv[0] && !argv[1] && main() == 19 ? 0 : 1;
}
