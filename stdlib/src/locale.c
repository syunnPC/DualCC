/* SPDX-License-Identifier: Apache-2.0 */
#include "internal.h"
#include <locale.h>
static unsigned categories;
size_t __dc_mb_max(void) {
    return categories & (1u << LC_CTYPE) ? 4 : 1;
}
char *setlocale(int cat, const char *name) {
    static char result[40];
    unsigned value = 0;
    if ((unsigned)cat > 5) {
        return NULL;
    }
    if (name) {
        if (!*name || !strcmp(name, "C.UTF-8") || !strcmp(name, "UTF-8")) {
            value = 62;
        } else if (strcmp(name, "C")) {
            if (cat != LC_ALL) {
                return NULL;
            }
            for (int i = 1; i <= 5; i++) {
                if (!strncmp(name, "C.UTF-8", 7)) {
                    value |= 1u << i;
                    name += 7;
                } else if (*name == 'C') {
                    name++;
                } else {
                    return NULL;
                }
                if (i < 5 && *name++ != ';') {
                    return NULL;
                }
            }
            if (*name) {
                return NULL;
            }
        }
        unsigned mask = cat ? 1u << cat : 62;
        categories = (categories & ~mask) | (value & mask);
    }
    if (cat || categories == 0 || categories == 62) {
        return categories & (cat ? 1u << cat : 62) ? "C.UTF-8" : "C";
    }
    result[0] = 0;
    for (int i = 1; i <= 5; i++) {
        if (i > 1) {
            strcat(result, ";");
        }
        strcat(result, categories & (1u << i) ? "C.UTF-8" : "C");
    }
    return result;
}
struct lconv *localeconv(void) {
    static struct lconv c = {".", "",  "",  "",  "",  "",  "",  "",  "",  "",  127, 127,
                             127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127};
    return &c;
}
