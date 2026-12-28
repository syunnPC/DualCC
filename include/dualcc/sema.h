/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_SEMA_H
#define DUALCC_SEMA_H
#include "ast.h"
#include "pp.h"
Unit *parse(Context *c, const char *path, Vec tokens);
Unit *frontend(Context *c, const PPOptions *options, const char *path);
void check_units(Context *c, const Vec *units);
Constant evaluate(Context *c, Ast *expr, bool ice);
#endif
