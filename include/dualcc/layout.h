/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_LAYOUT_H
#define DUALCC_LAYOUT_H
#include "image.h"
void lower(Code *c);
void exit_value(Code *c);
void dump_plans(Code *c, Ins *i, size_t block, size_t index);
void dump_group(Code *c, Ins *i, size_t block, size_t index, const char *role, size_t end);
#endif
