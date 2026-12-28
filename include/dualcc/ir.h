/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_IR_H
#define DUALCC_IR_H
#include "driver.h"
#define NONE SIZE_MAX
typedef struct IRType IRType;
typedef struct Name Name;
typedef struct Function Function;
typedef struct {
    IRType *type;
    size_t offset, bit, width;
} Field;
struct IRType {
    const char *code;
    size_t size, align, id;
    Vec fields;
};
typedef struct {
    size_t id, fixed;
    IRType *result;
    Vec params;
    bool variadic;
} Sig;
typedef struct {
    size_t offset;
    Name *name;
    uint64_t addend;
} Fix;
typedef struct {
    size_t size, align;
    const char *section;
    Bytes init;
    Vec fixes;
} Global;
struct Name {
    const char *text;
    size_t id, rva, size;
    Sig *sig;
    Global *global;
    Function *fn;
    Name *contract, *resolved;
    bool live, used, tentative, tls, data, special;
    const char *model;
};
typedef struct {
    size_t size, align, depth;
} Object;
typedef struct {
    size_t id;
    bool object;
} Binding;
typedef enum {
    CONST,
    MOV,
    LOCAL,
    SYMBOL,
    CAST,
    UN,
    BIN,
    ICMP,
    FBIN,
    FCMP,
    OFFSET,
    LOAD,
    STORE,
    COPY,
    FILL,
    CALL,
    ICALL,
    SYS,
    VASTART,
    VAARG,
    VACOPY,
    VAEND,
    ENV,
    SAVE,
    RESTORE,
    GOTO,
    IF,
    SWITCH,
    IJUMP,
    RET,
    HALT,
    UNREACHABLE,
    OP_COUNT
} Op;
typedef struct {
    uint64_t value;
    size_t label;
} Edge;
typedef struct {
    Op op;
    const char *sub;
    size_t d, a, b;
    uint64_t value;
    Vec args;
    Sig *sig;
    Name *name;
    IRType *type;
    size_t pc, end, resume;
    void *plan;
} Ins;
typedef struct {
    Vec ins;
    size_t pc, id;
} Block;
struct Function {
    Name *name;
    Vec regs, objects, params, blocks;
    size_t depth;
    void *plan;
    bool leaf;
};
typedef struct {
    Context *c;
    const char *os, *kind;
    Vec names, layouts, sigs;
    Map table;
    Name *entry;
    bool windows;
} Module;
typedef struct {
    const char *key;
    unsigned x, a, count;
} Sys;
extern const Sys syscalls[];
extern const size_t syscall_count;
size_t syscall_index(const char *key);
extern const char *const opcode[];
extern IRType *const i8, *const i16, *const i32, *const i64, *const f32, *const f64, *const ptr;
IRType *ir_scalar(const char *s);
bool isfp(IRType *t);
bool isobj(IRType *t);
bool ir_equal(IRType *a, IRType *b);
bool sig_matches(Sig *def, Sig *call);
Module *new_module(Context *c, const char *os);
Name *ir_name(Module *m, const char *s);
Sig *ir_sig(Module *m, IRType *result);
size_t *index_new(Context *c, size_t n);
void ir_check(Module *m);
Module *ir_build(Context *c, Unit *u, const char *os, bool helper);
Bytes ir_dump(Module *m);
Module *ir_read(Context *c, Bytes buf, const char *os);
void link_units(Context *c, Driver *d, Vec *modules, const char *root);
Bytes read_file(Context *c, const char *path);
void write_file(Context *c, const char *path, Bytes data);
static inline IRType *regtype(Function *f, size_t r) {
    return f->regs.data[r];
}
static inline size_t arg(Ins *i, size_t n) {
    return *(size_t *)i->args.data[n];
}
#endif
