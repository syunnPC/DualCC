/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_ABI_H
#define DUALCC_ABI_H
#include "packet.h"
typedef enum { GP, VEC, STACK } Bank;
typedef struct {
    Bank bank;
    size_t index, off, size;
    uint64_t cell;
} Piece;
typedef struct {
    IRType *type;
    bool indirect;
    size_t count;
    Piece lane[8];
} Arg;
typedef struct {
    Context *c;
    bool windows, arm, variadic;
    size_t gp, fp, stack;
} Cursor;
typedef struct {
    Cursor cur;
    Arg result, *args;
    size_t count;
} Plan;
typedef struct {
    Plan sides[2];
    Ins *call;
} Pair;
void sysv(Cursor *s, Arg *a, bool result);
void aapcs(Cursor *s, Arg *a, bool result);
void win64(Cursor *s, Arg *a, bool result);
void classify(Cursor *s, Arg *a, IRType *t, bool result);
void stack_arg(Cursor *s, Arg *a);
void lane(Arg *a, Bank bank, size_t id, size_t off, size_t n);
void plan_function(Module *m, Function *f);
void parameters(Code *c);
void call_op(Code *c, Ins *i);
void return_op(Code *c, Ins *i);
void variadic(Code *c, Ins *i);
void copy_cells(Code *c, uint64_t dst, bool di, size_t doff, uint64_t src, bool si, size_t soff,
                size_t size);
void cell_addr(Code *c, uint64_t d, bool indirect, size_t offset);
unsigned gp_id(Cursor *s, size_t id, bool result);
uint64_t bank_slot(Cursor *s, Bank bank, size_t id);
const char *helper_name(Context *c, Function *f, Ins *i);
#endif
