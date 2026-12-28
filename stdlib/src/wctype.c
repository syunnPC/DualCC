/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <ctype.h>
#include <wctype.h>
typedef struct {
    unsigned first;
    int value;
} Range;
#include "unicode.h"

static int lookup(const Range *table, size_t n, wint_t c) {
    if (c > 0x10ffff || (c >= 128 && MB_CUR_MAX == 1)) {
        return 0;
    }
    size_t lo = 0;
    while (lo < n) {
        size_t mid = lo + (n - lo) / 2;
        if (table[mid].first <= c) {
            lo = mid + 1;
        } else {
            n = mid;
        }
    }
    return lo ? table[lo - 1].value : 0;
}
static int properties(wint_t c) {
    return lookup(classes, sizeof classes / sizeof *classes, c);
}
wint_t towlower(wint_t c) {
    return c + lookup(lowercase, sizeof lowercase / sizeof *lowercase, c);
}
wint_t towupper(wint_t c) {
    return c + lookup(uppercase, sizeof uppercase / sizeof *uppercase, c);
}
int iswlower(wint_t c) {
    return properties(c) & WC_LOWER;
}
int iswupper(wint_t c) {
    return properties(c) & WC_UPPER;
}
int iswalpha(wint_t c) {
    return properties(c) & WC_ALPHA;
}
int iswdigit(wint_t c) {
    return properties(c) & WC_DIGIT;
}
int iswxdigit(wint_t c) {
    return c < 128 && isxdigit((int)c);
}
int iswalnum(wint_t c) {
    return properties(c) & (WC_ALPHA | WC_DIGIT);
}
int iswblank(wint_t c) {
    return properties(c) & WC_BLANK;
}
int iswspace(wint_t c) {
    return properties(c) & WC_SPACE;
}
int iswcntrl(wint_t c) {
    return properties(c) & WC_CONTROL;
}
int iswprint(wint_t c) {
    return properties(c) & WC_PRINT;
}
int iswgraph(wint_t c) {
    return (properties(c) & (WC_PRINT | WC_SPACE)) == WC_PRINT;
}
int iswpunct(wint_t c) {
    return (properties(c) & (WC_PRINT | WC_SPACE | WC_ALPHA | WC_DIGIT)) == WC_PRINT;
}
wctype_t wctype(const char *s) {
    static const char *names[] = {"alnum", "alpha", "blank", "cntrl", "digit", "graph",
                                  "lower", "print", "punct", "space", "upper", "xdigit"};
    for (unsigned i = 0; i < 12; i++) {
        if (!strcmp(names[i], s)) {
            return i + 1;
        }
    }
    return 0;
}
int iswctype(wint_t c, wctype_t t) {
    static int (*const tests[])(wint_t) = {iswalnum, iswalpha, iswblank, iswcntrl,
                                           iswdigit, iswgraph, iswlower, iswprint,
                                           iswpunct, iswspace, iswupper, iswxdigit};
    return t && t <= 12 ? tests[t - 1](c) : 0;
}
wctrans_t wctrans(const char *s) {
    return !strcmp(s, "tolower") ? 1 : !strcmp(s, "toupper") ? 2 : 0;
}
wint_t towctrans(wint_t c, wctrans_t t) {
    return t == 1 ? towlower(c) : t == 2 ? towupper(c) : c;
}
