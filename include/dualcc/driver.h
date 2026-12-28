/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_DRIVER_H
#define DUALCC_DRIVER_H
#include "sema.h"
typedef enum { MODE_LINK, MODE_COMPILE, MODE_CHECK, MODE_PP } Mode;
typedef struct {
    PPOptions pp;
    Vec inputs;
    Map pe_imports;
    Mode mode;
    const char *target, *kind, *output, *name, *dump_ir, *dump_lowering, *unwind;
    bool nostdlib, stdlib_source, pie, strict_machine, report, experimental_no_unwind;
} Driver;
Driver parse_driver(Context *c, int argc, char **argv);
int run_driver(int argc, char **argv);
const char *installation_root(Context *c, const char *program);
void write_preprocessed(Context *c, const char *path, const Vec *tokens);
#endif
