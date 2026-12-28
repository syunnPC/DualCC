/* SPDX-License-Identifier: Apache-2.0 */
#include "check.h"
#include <errno.h>
#include <limits.h>
#include <locale.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <wchar.h>
#include <wctype.h>

static void check_modes(void) {
    char path[L_tmpnam];
    CHECK(tmpnam(path));
    static const char *bad[] = {"",   "b",    "rgarbage+x", "rx",  "r++", "wxx",
                                "ax", "wbxb", "rbb",        "wx+", "w+x+"};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
        errno = 0;
        CHECK(!fopen(path, bad[i]) && errno == EINVAL);
    }
    static const char *good[] = {"wx", "wbx", "w+x", "w+bx", "wb+x", "ab+", "a+b"};
    for (size_t i = 0; i < sizeof good / sizeof *good; i++) {
        FILE *f = fopen(path, good[i]);
        CHECK(f && !fclose(f) && !remove(path));
    }
    FILE *f = tmpfile();
    CHECK(f && !setvbuf(f, NULL, _IOFBF, BUFSIZ * 2));
    CHECK(!fputs("XY", f) && freopen(NULL, "a+", f) == f && !fwide(f, 0));
    CHECK(!fseek(f, 0, SEEK_SET) && fputc('Z', f) == 'Z' && ftell(f) == 3);
    CHECK(freopen(NULL, "r+", f) == f && ftell(f) == 0 && fputc('A', f) == 'A');
    rewind(f);
    CHECK(fgetc(f) == 'A');
    CHECK(fgetc(f) == 'Y');
    CHECK(fgetc(f) == 'Z');
    CHECK(!fclose(f));
}
static void check_alloc(void) {
    unsigned char *slots[256];
    for (size_t j = 0; j < 256; j++) {
        size_t size = 32 + (j * 193) % 8192;
        slots[j] = malloc(size);
        CHECK(slots[j] && !((uintptr_t)slots[j] % 16));
        slots[j][0] = (unsigned char)j;
        slots[j][31] = 42;
    }
    for (size_t j = 0; j < 256; j += 2) {
        free(slots[j]);
        slots[j] = malloc(0);
        CHECK(slots[j]);
    }
    for (size_t j = 1; j < 256; j += 2) {
        unsigned char *p = realloc(slots[j], 32);
        CHECK(p && p[0] == j && p[31] == 42);
        p = realloc(p, 131072);
        CHECK(p && p[0] == j && p[31] == 42);
        free(p);
        free(slots[j - 1]);
    }
    void *z = malloc(0);
    void *guard = malloc(32);
    CHECK(z && guard && z != guard);
    free(guard);
    free(z);
}
static void check_time(void) {
    struct tm hi = {.tm_year = INT_MAX, .tm_mon = INT_MAX, .tm_mday = INT_MAX};
    struct tm lo = {.tm_year = INT_MIN, .tm_mon = INT_MIN, .tm_mday = INT_MIN};
    errno = 0;
    CHECK(mktime(&hi) == (time_t)-1 && errno == EOVERFLOW);
    errno = 0;
    CHECK(mktime(&lo) == (time_t)-1 && errno == EOVERFLOW);
    struct tm t = {.tm_year = INT_MAX, .tm_mon = 0, .tm_mday = 1};
    char s[6] = "aaaaa";
    wchar_t w[6] = L"aaaaa";
    CHECK(!strftime(s, 4, "%Y", &t) && s[4] == 'a');
    CHECK(!wcsftime(w, 4, L"%Y", &t) && w[4] == L'a');
    CHECK(!strftime(s, 0, "%Y", &t));
}
static void check_classes(void) {
    CHECK(MB_CUR_MAX == 1 && !iswalpha(0x100) && !iswprint(0x4e00) && towlower(0x100) == 0x100);
    CHECK(setlocale(LC_CTYPE, "UTF-8") && MB_CUR_MAX == 4);
    static const unsigned pairs[][2] = {{0x100, 0x101},   {0x181, 0x253},     {0x386, 0x3ac},
                                        {0x410, 0x430},   {0x531, 0x561},     {0x13a0, 0xab70},
                                        {0x1c90, 0x10d0}, {0x10400, 0x10428}, {0x1e900, 0x1e922}};
    for (size_t j = 0; j < sizeof pairs / sizeof *pairs; j++) {
        unsigned a = pairs[j][0], b = pairs[j][1];
        CHECK(iswalpha(a) && iswupper(a) && iswlower(b) && towupper(b) == a && towlower(a) == b);
    }
    CHECK(towlower(0x130) == 'i' && towupper(0x1f80) == 0x1f88 && towupper(0xdf) == 0xdf);
    CHECK(iswalpha(0x5b0) && iswalpha(0x4e00) && iswalpha(0x20000) && iswupper(0x1d400));
    CHECK(iswdigit(0x660) && iswdigit(0x1d7ce) && !iswdigit(0xb2));
    CHECK(iswblank(0xa0) && iswspace(0x2007) && iswspace(0x2028) && !iswblank(0x2028));
    CHECK(iswcntrl(0x85) && !iswprint(0x85) && iswpunct(0x2014) && iswgraph(0x221e));
    CHECK(!iswprint(0xd800) && !iswprint(0x10ffff) && !iswalpha(0x110000) &&
          towupper(WEOF) == WEOF);
    CHECK(setlocale(LC_CTYPE, "C") && !iswdigit(0x660) && !iswspace(0x3000));
}
int main(void) {
    check_modes();
    check_alloc();
    check_time();
    check_classes();
    return 0;
}
