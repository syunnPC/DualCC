/* SPDX-License-Identifier: Apache-2.0 */
double dot_pairs(unsigned, ...);
int main(void) {
    return dot_pairs(9u, 1, 0.5, 2, 1.5, 3, 2.5, 4, 3.5, 5, 4.5, 6, 5.5, 7, 6.5, 8, 7.5, 9, 8.5) !=
           262.5;
}
