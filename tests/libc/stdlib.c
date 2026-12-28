/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <stdint.h>
#include <limits.h>
#include <errno.h>
#include <math.h>
#include <float.h>
#include <string.h>
static int cmp(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}
static void finish(void) {
    puts("last");
}
static void begin(void) {
    puts("first");
}
int main(int argc, char **argv) {
    const char *epoch = getenv("SOURCE_DATE_EPOCH");
    CHECK(argc == 1 && argv[0] && !argv[1] && epoch && !strcmp(epoch, "0"));
    CHECK(!getenv("DUALCC_UNUSED_ENV_479"));
    void *slots[64] = {0};
    size_t sizes[64] = {0};
    srand(73);
    int first = rand();
    srand(73);
    CHECK(first == rand() && first >= 0);
    for (unsigned i = 0; i < 1024; i++) {
        unsigned j = (unsigned)rand() % 64;
        size_t n = (unsigned)rand() % 8192 + 1;
        unsigned char *p = realloc(slots[j], n);
        CHECK(p && !((uintptr_t)p % 16));
        if (sizes[j]) {
            CHECK(p[0] == j && p[(sizes[j] < n ? sizes[j] : n) - 1] == j);
        }
        memset(p, (int)j, n);
        slots[j] = p;
        sizes[j] = n;
        if (i % 5 == 0) {
            free(slots[j]);
            slots[j] = NULL;
            sizes[j] = 0;
        }
    }
    for (int j = 0; j < 64; j++) {
        free(slots[j]);
    }
    free(NULL);
    int *p = calloc(40, sizeof *p);
    CHECK(p && p[39] == 0);
    p[0] = 123;
    CHECK(!realloc(p, SIZE_MAX) && p[0] == 123);
    free(p);
    CHECK(!calloc(SIZE_MAX, 2));
    for (size_t align = 16; align <= 8192; align *= 2) {
        void *v = aligned_alloc(align, align * 2);
        CHECK(v && (uintptr_t)v % align == 0);
        free(v);
    }
    int list[] = {8, 1, 5, 2, 3, 3, -1}, key = 5;
    qsort(list, 7, sizeof(int), cmp);
    CHECK(list[0] == -1 && list[6] == 8 && bsearch(&key, list, 7, sizeof(int), cmp) == list + 5);
    char *end;
    CHECK(strtol(" -0x23zzz", &end, 0) == -35 && !strcmp(end, "zzz"));
    CHECK(strtoull("18446744073709551615", NULL, 10) == ULLONG_MAX);
    errno = 0;
    CHECK(strtol("9223372036854775808", NULL, 10) == LONG_MAX && errno == ERANGE);
    errno = 0;
    CHECK(isinf(strtod("1e500", &end)) && errno == ERANGE && !*end);
    CHECK(isnan(strtof("nan(42)", NULL)) && isinf(strtold("-INFINITY", NULL)));
    CHECK(strtod("0x1.8p+2!", &end) == 6 && *end == '!' &&
          strtof("1.000000059604644775390625", NULL) == 1.0f);
    CHECK(strtod("1.00000000000000011102230246251565404236316680908203125", NULL) == 1);
    CHECK(strtod("1.00000000000000011102230246251565404236316680908203126", NULL) ==
          0x1.0000000000001p0);
    CHECK(atof("1.5") == 1.5 && atoi("12") == 12 && atol("-51") == -51 && atoll("9") == 9);
    CHECK(div(-7, 3).quot == -2 && ldiv(-7, 3).rem == -1 && lldiv(7, -3).quot == -2);
    CHECK(abs(-4) == 4 && labs(-5) == 5 && llabs(-6) == 6);
    CHECK(system(NULL) && !system("true") && system("false") == 256);
    CHECK(!system("echo ok > build/command-output"));
    FILE *f = fopen("build/command-output", "r");
    char buf[8];
    CHECK(f && fgets(buf, sizeof buf, f) && !strcmp(buf, "ok\n") && !fclose(f) &&
          !remove("build/command-output"));
    CHECK(!atexit(finish) && !atexit(begin));
    return 0;
}
