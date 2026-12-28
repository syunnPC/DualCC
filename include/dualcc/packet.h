/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DUALCC_PACKET_H
#define DUALCC_PACKET_H
#include "ir.h"
typedef struct Image Image;
typedef struct {
    Context *c;
    Module *m;
    Image *image;
    Function *f;
    size_t pc, lines;
    FILE *dump;
    unsigned side, live;
    bool output;
    unsigned char *text;
    size_t start, limit;
} Code;
void packet(Code *c, char family, uint64_t bits, size_t n);
void x(Code *c, uint32_t op);
void arm(Code *c, uint32_t word);
void kx(Code *c, uint64_t v);
void ka(Code *c, unsigned r, uint64_t v);
void k(Code *c, uint64_t v);
void address(Code *c, uint64_t target);
void frame(Code *c, uint64_t d);
size_t allocate_object(Context *c, Object *o, size_t depth);
void local_address(Code *c, Object *o, uint64_t offset);
void read_slot(Code *c, uint64_t d);
void write_slot(Code *c, uint64_t d);
void transfer(Code *c, uint64_t d);
void keep(Code *c);
void back(Code *c);
void from_v(Code *c);
void to_v(Code *c);
void memaddr(Code *c);
void access_mem(Code *c, size_t width, bool store);
void norm(Code *c, size_t width, bool sign);
void arithmetic_op(Code *c, const char *s);
void comparison(Code *c, const char *s);
void jump_to(Code *c, size_t pc);
void jump_ptr(Code *c);
void conditional_jump(Code *c, size_t yes, size_t no);
void trap(Code *c);
void do_sys(Code *c, const char *key);
void prolog(Code *c);
void epilog(Code *c);
void stage(Code *c);
void invoke(Code *c);
void bare_return(Code *c);
void open_flags(Code *c, uint64_t src);
void sys_op(Code *c, Ins *i);
void effect(Code *c, Ins *i);
void two(Code *c, uint64_t a, uint64_t b, size_t width, bool sign, bool shift);
static inline uint64_t slot(size_t r) {
    return -UINT64_C(320) - 16 * (r + 1);
}
static inline void read_reg(Code *c, size_t r) {
    read_slot(c, slot(r));
}
static inline void write_reg(Code *c, size_t r) {
    norm(c, regtype(c->f, r)->size, false);
    write_slot(c, slot(r));
}
static inline void pointer_reg(Code *c, size_t r) {
    read_reg(c, r);
    from_v(c);
}
static inline size_t label_pc(Code *c, size_t l) {
    Block *b = c->f->blocks.data[l];
    return b->pc;
}
#endif
