/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_SOURCE_H
#define DUALCC_SOURCE_H
#include "base.h"
typedef struct {
    size_t line, column;
} Position;
typedef struct {
    const char *path, *text;
    Position *positions;
    const Loc *include;
} Source;
char *host_getcwd(char *buf, size_t size);
const char *normalize_path(Context *c, const char *path);
Source *source_read(Context *c, const char *path, const Loc *include);
Source *source_text(Context *c, const char *path, const char *text, const Loc *include);
Loc source_loc(const Source *s, const char *p);
uint32_t utf_read(Context *c, const Loc *at, const char **p);
uint32_t ucn_read(Context *c, const Loc *at, const char **p);
void utf_write(Context *c, Bytes *b, uint32_t cp);
bool ident_char(uint32_t cp, bool first);
int digit_value(int ch);
#endif
