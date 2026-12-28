/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#define Unit wchar_t
#define Value wchar_t
#define Buffer wchar_t
#define Code wchar_t
#define S(name) wcs##name
#define M(name) wmem##name
#include "strings.h"
wchar_t *wcstok(wchar_t *restrict s, const wchar_t *restrict delim, wchar_t **restrict p) {
    return tokenize(s, delim, p);
}
