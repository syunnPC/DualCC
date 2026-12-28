/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <tgmath.h>
#define KIND(x) _Generic((x), float: 1, double: 2, long double: 3, default: 0)
int main(void) {
    int k = 0;
    CHECK(KIND(sin(1)) == 2 && KIND(sin(1.0f)) == 1 && KIND(sin(1.0L)) == 3);
    CHECK(KIND(pow(2, 3.0f)) == 2 && KIND(fma(1.0f, 2.0f, 1.0L)) == 3);
    CHECK(KIND(ldexp(1.0f, 1)) == 1 && KIND(scalbln(1.0f, 2L)) == 1);
    CHECK(KIND(frexp(1.0f, &k)) == 1 && KIND(remquo(1.0f, 2.0f, &k)) == 1);
    CHECK(KIND(nexttoward(1.0f, 1.0L)) == 1);
    float a = 2, b = 3, c = 4;
    float result = fma(a++, b++, c++);
    CHECK(result == 10 && a == 3 && b == 4 && c == 5);
    CHECK(frexp(a, &k) == 0.75f && k == 2);
    return 0;
}
