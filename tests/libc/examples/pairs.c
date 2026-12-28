/* SPDX-License-Identifier: Apache-2.0 */
#include <stdarg.h>
double dot_pairs(unsigned count, ...) {
    va_list args;
    va_start(args, count);
    double total = 0;
    for (unsigned i = 0; i < count; i++) {
        int coefficient = va_arg(args, int);
        double value = va_arg(args, double);
        total += coefficient * value;
    }
    va_end(args);
    return total;
}
