/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/ir.h"
const char *const opcode[] = {"const", "mov",  "local", "symbol",     "cast",    "un",    "bin",
                              "icmp",  "fbin", "fcmp",  "offset",     "load",    "store", "copy",
                              "fill",  "call", "icall", "sys",        "vastart", "vaarg", "vacopy",
                              "vaend", "env",  "save",  "restore",    "goto",    "if",    "switch",
                              "ijump", "ret",  "halt",  "unreachable"};
_Static_assert(sizeof opcode / sizeof *opcode == OP_COUNT, "missing DCC1 opcode");
#define SCALAR(n, w)                                                                               \
    static const IRType n##_type = {.code = #n, .size = (w), .align = (w)};                        \
    IRType *const n = (IRType *)&n##_type
SCALAR(i8, 1);
SCALAR(i16, 2);
SCALAR(i32, 4);
SCALAR(i64, 8);
SCALAR(f32, 4);
SCALAR(f64, 8);
SCALAR(ptr, 8);
IRType *ir_scalar(const char *s) {
    IRType *types[] = {i8, i16, i32, i64, f32, f64, ptr};
    for (size_t i = 0; i < 7; i++) {
        if (same(s, types[i]->code)) {
            return types[i];
        }
    }
    return NULL;
}
bool isfp(IRType *t) {
    return t == f32 || t == f64;
}
bool isobj(IRType *t) {
    return t && (same(t->code, "struct") || same(t->code, "union"));
}
bool ir_equal(IRType *a, IRType *b) {
    if (a == b) {
        return true;
    }
    if (!isobj(a) || !isobj(b) || a->size != b->size || a->align != b->align ||
        !same(a->code, b->code) || a->fields.len != b->fields.len) {
        return false;
    }
    for (size_t i = 0; i < a->fields.len; i++) {
        Field *x = a->fields.data[i], *y = b->fields.data[i];
        if (x->offset != y->offset || x->bit != y->bit || x->width != y->width ||
            !ir_equal(x->type, y->type)) {
            return false;
        }
    }
    return true;
}
bool sig_matches(Sig *def, Sig *call) {
    if (!def || !call || !ir_equal(def->result, call->result)) {
        return false;
    }
    if ((!def->fixed && def->variadic) || (!call->fixed && call->variadic && !call->params.len)) {
        return true;
    }
    if (def->fixed > call->params.len || (!def->variadic && def->fixed != call->params.len)) {
        return false;
    }
    for (size_t j = 0; j < def->fixed; j++) {
        if (!ir_equal(def->params.data[j], call->params.data[j])) {
            return false;
        }
    }
    return true;
}
Module *new_module(Context *c, const char *os) {
    Module *m = NEW(c, Module);
    *m = (Module){.c = c, .os = os, .windows = same(os, "windows"), .kind = "auto"};
    return m;
}
Name *ir_name(Module *m, const char *s) {
    Name *n = get(&m->table, s);
    if (!n) {
        n = NEW(m->c, Name);
        n->id = m->names.len;
        n->text = s;
        push(m->c, &m->names, n);
        set(m->c, &m->table, s, n);
    }
    return n;
}
Sig *ir_sig(Module *m, IRType *result) {
    Sig *s = NEW(m->c, Sig);
    s->id = m->sigs.len;
    s->result = result;
    push(m->c, &m->sigs, s);
    return s;
}
size_t *index_new(Context *c, size_t n) {
    size_t *p = NEW(c, size_t);
    *p = n;
    return p;
}
const Sys syscalls[] = {

    {"read", 0, 63, 3},
    {"write", 1, 64, 3},
    {"readv", 19, 65, 3},
    {"writev", 20, 66, 3},
    {"pread64", 17, 67, 4},
    {"pwrite64", 18, 68, 4},
    {"openat", 257, 56, 4},
    {"close", 3, 57, 1},
    {"lseek", 8, 62, 3},
    {"newfstatat", 262, 79, 4},
    {"fstat", 5, 80, 2},
    {"statx", 332, 291, 5},
    {"faccessat", 269, 48, 3},
    {"faccessat2", 439, 439, 4},
    {"readlinkat", 267, 78, 4},
    {"getdents64", 217, 61, 3},
    {"getcwd", 79, 17, 2},
    {"chdir", 80, 49, 1},
    {"mkdirat", 258, 34, 3},
    {"unlinkat", 263, 35, 3},
    {"renameat", 264, 38, 4},
    {"renameat2", 316, 276, 5},
    {"linkat", 265, 37, 5},
    {"ftruncate", 77, 46, 2},
    {"fchmod", 91, 52, 2},
    {"fsync", 74, 82, 1},
    {"fdatasync", 75, 83, 1},
    {"fcntl", 72, 25, 3},
    {"ioctl", 16, 29, 3},
    {"dup", 32, 23, 1},
    {"dup3", 292, 24, 3},
    {"pipe2", 293, 59, 2},
    {"ppoll", 271, 73, 5},
    {"pselect6", 270, 72, 6},
    {"brk", 12, 214, 1},
    {"mmap", 9, 222, 6},
    {"mprotect", 10, 226, 3},
    {"munmap", 11, 215, 2},
    {"mremap", 25, 216, 5},
    {"madvise", 28, 233, 3},
    {"getrandom", 318, 278, 3},
    {"clock_gettime", 228, 113, 2},
    {"clock_getres", 229, 114, 2},
    {"clock_nanosleep", 230, 115, 4},
    {"nanosleep", 35, 101, 2},
    {"gettimeofday", 96, 169, 2},
    {"getrusage", 98, 165, 2},
    {"times", 100, 153, 1},
    {"prlimit64", 302, 261, 4},
    {"rt_sigaction", 13, 134, 4},
    {"rt_sigprocmask", 14, 135, 4},
    {"rt_sigpending", 127, 136, 2},
    {"rt_sigsuspend", 130, 133, 2},
    {"rt_sigreturn", 15, 139, 0},
    {"sigaltstack", 131, 132, 2},
    {"kill", 62, 129, 2},
    {"tgkill", 234, 131, 3},
    {"getpid", 39, 172, 0},
    {"getppid", 110, 173, 0},
    {"gettid", 186, 178, 0},
    {"getuid", 102, 174, 0},
    {"geteuid", 107, 175, 0},
    {"getgid", 104, 176, 0},
    {"getegid", 108, 177, 0},
    {"clone", 56, 220, 5},
    {"execve", 59, 221, 3},
    {"wait4", 61, 260, 4},
    {"exit", 60, 93, 1},
    {"exit_group", 231, 94, 1},
    {"uname", 63, 160, 1},
    {"futex", 202, 98, 6},
    {"sched_yield", 24, 124, 0},
};
const size_t syscall_count = sizeof syscalls / sizeof *syscalls;
size_t syscall_index(const char *key) {
    for (size_t j = 0; j < syscall_count; j++) {
        if (same(key, syscalls[j].key)) {
            return j;
        }
    }
    return syscall_count;
}
