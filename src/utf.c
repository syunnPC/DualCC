/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/source.h"
int digit_value(int ch) {
    if (ch >= '0' && ch <= '9') {
        return ch - '0';
    }
    if (ch >= 'a' && ch <= 'f') {
        return ch - 'a' + 10;
    }
    if (ch >= 'A' && ch <= 'F') {
        return ch - 'A' + 10;
    }
    return -1;
}
static void validate(Context *c, const Loc *at, uint32_t v) {
    if (v > 0x10ffff || (v >= 0xd800 && v <= 0xdfff)) {
        fail(c, at, "invalid Unicode scalar value");
    }
}
uint32_t utf_read(Context *c, const Loc *at, const char **p) {
    unsigned a = (unsigned char)*(*p)++;
    if (a < 128) {
        return a;
    }
    if (a < 194 || a > 244) {
        fail(c, at, "invalid UTF-8 lead byte");
    }
    unsigned n = a < 224 ? 1 : a < 240 ? 2 : 3;
    uint32_t v = a & (63u >> n);
    for (unsigned i = 0; i < n; i++) {
        unsigned b = (unsigned char)*(*p)++;
        if ((b & 192) != 128) {
            fail(c, at, "invalid UTF-8 continuation");
        }
        v = (v << 6) | (b & 63);
    }
    if ((n == 2 && v < 2048) || (n == 3 && v < 65536)) {
        fail(c, at, "overlong UTF-8 sequence");
    }
    validate(c, at, v);
    return v;
}
uint32_t ucn_read(Context *c, const Loc *at, const char **p) {
    (*p)++;
    int n = *(*p)++ == 'u' ? 4 : 8;
    uint32_t cp = 0;
    while (n--) {
        int d = digit_value(*(*p)++);
        if (d < 0) {
            fail(c, at, "malformed universal character name");
        }
        cp = (cp << 4) | (unsigned)d;
    }
    validate(c, at, cp);
    if (cp < 160 && cp != 36 && cp != 64 && cp != 96) {
        fail(c, at, "invalid universal character name");
    }
    return cp;
}
void utf_write(Context *c, Bytes *b, uint32_t cp) {
    if (cp < 128) {
        put_le(c, b, cp, 1);
        return;
    }
    unsigned n = cp < 2048 ? 1 : cp < 65536 ? 2 : 3;
    put_le(c, b, (n == 1 ? 192u : n == 2 ? 224u : 240u) | (cp >> (6 * n)), 1);
    while (n) {
        n--;
        put_le(c, b, 128 | ((cp >> (6 * n)) & 63), 1);
    }
}
bool ident_char(uint32_t cp, bool first) {
    if (cp < 128) {
        return cp == '_' || (cp >= 'a' && cp <= 'z') || (cp >= 'A' && cp <= 'Z') ||
               (!first && cp >= '0' && cp <= '9');
    }
    if (first && ((cp >= 0x300 && cp <= 0x36f) || (cp >= 0x1dc0 && cp <= 0x1dff) ||
                  (cp >= 0x20d0 && cp <= 0x20ff) || (cp >= 0xfe20 && cp <= 0xfe2f))) {
        return false;
    }
    if (cp >= 65536) {
        return cp <= 0xefffd && (cp & 65535) < 65534;
    }
    static const uint16_t ranges[][2] = {
        {0xa8, 0xa8},     {0xaa, 0xaa},     {0xad, 0xad},     {0xaf, 0xaf},     {0xb2, 0xb5},
        {0xb7, 0xba},     {0xbc, 0xbe},     {0xc0, 0xd6},     {0xd8, 0xf6},     {0xf8, 0x167f},
        {0x1681, 0x180d}, {0x180f, 0x1fff}, {0x200b, 0x200d}, {0x202a, 0x202e}, {0x203f, 0x2040},
        {0x2054, 0x2054}, {0x2060, 0x206f}, {0x2070, 0x218f}, {0x2460, 0x24ff}, {0x2776, 0x2793},
        {0x2c00, 0x2dff}, {0x2e80, 0x2fff}, {0x3004, 0x3007}, {0x3021, 0x302f}, {0x3031, 0x303f},
        {0x3040, 0xd7ff}, {0xf900, 0xfd3d}, {0xfd40, 0xfdcf}, {0xfdf0, 0xfe44}, {0xfe47, 0xfffd}};
    for (size_t i = 0; i < sizeof ranges / sizeof *ranges; i++) {
        if (cp >= ranges[i][0] && cp <= ranges[i][1]) {
            return true;
        }
    }
    return false;
}
