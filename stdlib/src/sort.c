/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <inttypes.h>
typedef int (*Compare)(const void *, const void *);
void *bsearch(const void *key, const void *data, size_t n, size_t w, Compare cmp) {
    const char *p = data;
    while (n) {
        size_t i = n / 2;
        int r = cmp(key, p + i * w);
        if (!r) {
            return (void *)(p + i * w);
        }
        if (r > 0) {
            p += (i + 1) * w;
            n -= i + 1;
        } else {
            n = i;
        }
    }
    return NULL;
}
static void swap(unsigned char *a, unsigned char *b, size_t w) {
    while (w--) {
        unsigned char t = *a;
        *a++ = *b;
        *b++ = t;
    }
}
static void sift(unsigned char *p, size_t i, size_t n, size_t w, Compare cmp) {
    while (i < n / 2) {
        size_t j = 2 * i + 1;
        if (j + 1 < n && cmp(p + j * w, p + (j + 1) * w) < 0) {
            j++;
        }
        if (cmp(p + i * w, p + j * w) >= 0) {
            break;
        }
        swap(p + i * w, p + j * w, w);
        i = j;
    }
}
void qsort(void *data, size_t n, size_t w, Compare cmp) {
    unsigned char *p = data;
    for (size_t i = n / 2; i;) {
        sift(p, --i, n, w, cmp);
    }
    while (n > 1) {
        swap(p, p + --n * w, w);
        sift(p, 0, n, w, cmp);
    }
}
static uint64_t seed = 1;
void srand(unsigned s) {
    seed = s;
}
int rand(void) {
    seed = seed * 6364136223846793005UL + 1442695040888963407UL;
    return (int)(seed >> 33);
}
int abs(int x) {
    return x < 0 ? -x : x;
}
div_t div(int x, int y) {
    div_t d = {x / y, x % y};
    return d;
}
long labs(long x) {
    return x < 0 ? -x : x;
}
ldiv_t ldiv(long x, long y) {
    ldiv_t d = {x / y, x % y};
    return d;
}
long long llabs(long long x) {
    return x < 0 ? -x : x;
}
lldiv_t lldiv(long long x, long long y) {
    lldiv_t d = {x / y, x % y};
    return d;
}
intmax_t imaxabs(intmax_t x) {
    return x < 0 ? -x : x;
}
imaxdiv_t imaxdiv(intmax_t x, intmax_t y) {
    imaxdiv_t d = {x / y, x % y};
    return d;
}
