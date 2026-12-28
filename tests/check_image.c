/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/image.h"
#include <inttypes.h>
#include <stdlib.h>

static void check(bool yes) {
    if (!yes) {
        fputs("incorrect paired image or lowering record\n", stderr);
        exit(EXIT_FAILURE);
    }
}
static size_t separator(const char *s, size_t n) {
    const char *p = s;
    for (size_t j = 0; j < n; j++) {
        p = strchr(p, ',');
        check(p != NULL);
        p++;
    }
    return (size_t)(p - s);
}
static bool wrapper(char family, unsigned char *p, size_t n) {
    if (family == 'A') {
        return n == 8 && get_le(p, 4) == 0x908d4490;
    }
    if (family == 'P') {
        return n == 8 && get_le(p, 8) == UINT64_C(0x90909090901d8d4c);
    }
    if (family == 'C') {
        return n == 4 && get_le(p, 4) == 0x9055ff90;
    }
    if (family != 'X' || p[n - 1] != 0x90) {
        return false;
    }
    if (n == 8) {
        return get_le(p, 4) == 0xf2909090 && p[4] == 15;
    }
    unsigned rd = p[0] & 31;
    return n == 4 && (rd == 1 || rd == 6 || (rd >= 8 && rd <= 16));
}
static void lowering(Context *c, const char *path, unsigned char *text, size_t start, size_t size) {
    Bytes bytes = read_file(c, path);
    char *p = finish(c, &bytes);
    size_t lines = 0, pc = start, end = start;
    bool footer = false;
    unsigned char *groups = alloc_array(c, size + 1, 1), *labels = alloc_array(c, size + 1, 1);
    int plan = 0;
    while (*p) {
        char *eol = strchr(p, '\n');
        check(eol && !footer);
        *eol = 0;
        uint64_t addr = 0;
        size_t len = 0;
        if (!strncmp(p, "[\"packet\",", 10)) {
            char family = 0, hex[17] = {0};
            int consumed = 0;
            check(sscanf(p, "[\"packet\",\"%16" SCNx64 "\",\"%c\",\"%16[0-9a-f]\"]%n", &addr,
                         &family, hex, &consumed) == 3 &&
                  p[consumed] == 0);
            len = strlen(hex) / 2;
            check(pc == addr && (len == 4 || len == 8) && len <= end - pc);
            unsigned char raw[8] = {0};
            for (size_t j = 0; j < len; j++) {
                raw[j] =
                    (unsigned char)(digit_value(hex[j * 2]) * 16 + digit_value(hex[j * 2 + 1]));
            }
            check(wrapper(family, raw, len) && !memcmp(text + pc - start, raw, len));
            if (family == 'C') {
                check(pc - start >= 16 && get_le(text + pc - start - 12, 4) == 0x1000009e &&
                      get_le(text + pc - start - 4, 4) == 0xd61f0220);
            }
            pc += len;
        } else if (!strncmp(p, "[\"group\",", 9)) {
            check(!plan && pc == end &&
                  sscanf(p + separator(p, 5), "\"%16" SCNx64 "\",%zu,", &addr, &len) == 2 &&
                  addr == pc && len <= size - (pc - start));
            groups[pc - start] = 1;
            end = pc + len;
        } else if (!strncmp(p, "[\"label\",", 9)) {
            check(sscanf(p + separator(p, 3), "\"%16" SCNx64 "\"", &addr) == 1 && addr >= start &&
                  addr < start + size);
            labels[addr - start] = 1;
        } else if (!strncmp(p, "[\"plan\",", 8)) {
            check(!strncmp(p + separator(p, 4), plan ? "\"arm64\",[" : "\"amd64\",[", 9));
            plan = !plan;
        } else if (!strncmp(p, "[\"end\",", 7)) {
            check(sscanf(p, "[\"end\",%zu]", &len) == 1 && len == lines);
            footer = true;
        } else {
            check(!strncmp(p, lines ? "[\"sym\"," : "[\"dcc-lower\",1,", lines ? 7 : 15));
        }
        lines++;
        p = eol + 1;
    }
    check(!plan && footer && pc == end && pc == start + size);
    for (size_t j = 0; j < size; j++) {
        check(!labels[j] || groups[j]);
    }
}
int main(int argc, char **argv) {
    check(argc == 3 || argc == 5);
    Context *c = context_create();
    if (setjmp(c->abort)) {
        context_destroy(c);
        return 1;
    }
    Bytes x = read_file(c, argv[1]), a = read_file(c, argv[2]);
    check(x.len == a.len && x.len > 4096);
    bool win = x.data[0] == 'M';
    size_t field = win ? get_le(x.data + 60, 4) + 4 : 18;
    check(field < x.len - 1 && get_le(x.data + field, 2) == (win ? 0x8664 : 62) &&
          get_le(a.data + field, 2) == (win ? 0xaa64 : 183));
    for (size_t j = 0; j < x.len; j++) {
        check(j == field || j == field + 1 || x.data[j] == a.data[j]);
    }
    if (argc == 5) {
        size_t start = win ? get_le(x.data + 412, 4) : get_le(x.data + 128, 8),
               size = win ? get_le(x.data + 400, 4) : get_le(x.data + 152, 8);
        Bytes common = read_file(c, argv[4]);
        check(start < x.len && size <= x.len - start && common.len == size &&
              !memcmp(common.data, x.data + start, size));
        lowering(c, argv[3], common.data, start, size);
    }
    context_destroy(c);
    return EXIT_SUCCESS;
}
