/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_PP_H
#define DUALCC_PP_H
#include "token.h"
typedef struct {
    const char *text;
    bool undef;
} MacroOption;
typedef struct {
    Vec dirs, options;
    const char *sysroot;
    bool bundled_only;
} PPOptions;
typedef struct {
    Context *c;
    const PPOptions *options;
    Map macros;
    Vec output, files, pragma_stack;
    const char *date, *time;
    Vec history;
    unsigned pragmas;
} PP;
Vec preprocess(Context *c, const PPOptions *options, const char *path);
void pp_print(Context *c, FILE *out, const Vec *tokens);
void pp_file(PP *p, Source *source);
void pp_include(PP *p, Source *source, Token *directive, Vec args);
void pp_define(PP *p, Vec line, bool builtin);
void pp_undef(PP *p, Token *name);
bool pp_unchanged(PP *p, size_t revision);
void pp_pragma(PP *p, Vec line);
Vec expand(PP *p, Vec tokens);
Vec expand_source(PP *p, Vec tokens);
bool pp_eval(PP *p, Vec tokens);
const char *quoted(Context *c, const char *s);
#endif
