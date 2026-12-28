/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/packet.h"
#include "encoding.h"
void frame(Code *c, uint64_t d) {
    kx(c, d);
    x(c, X64_MOV_R11_RAX);
    x(c, X64_ADD_R11_RBP);
    ka(c, 15, d);
    arm(c, A64_ADD_X17_X29_X15);
}
size_t allocate_object(Context *c, Object *o, size_t depth) {
    size_t end = add_size(c, depth, o->size);
    if (o->align <= STACK_ALIGNMENT) {
        return align_size(c, end, o->align);
    }
    /* Both FP and the low end of the reservation are multiples of 16. */
    return align_size(c, add_size(c, end, o->align - STACK_ALIGNMENT), STACK_ALIGNMENT);
}
static void right_operand(Code *c) {
    x(c, X64_MOV_RCX_RDX);
    arm(c, A64_MOV_X1_X2);
}
static void combine_immediate(Code *c, const char *op, uint64_t value) {
    keep(c);
    k(c, value);
    right_operand(c);
    arithmetic_op(c, op);
}
void local_address(Code *c, Object *o, uint64_t offset) {
    if (o->align <= STACK_ALIGNMENT) {
        frame(c, offset - o->depth);
        to_v(c);
        return;
    }
    uint64_t mask = o->align - 1;
    frame(c, mask - o->depth);
    to_v(c);
    combine_immediate(c, "and", ~mask);
    if (offset) {
        combine_immediate(c, "add", offset);
    }
}
void read_slot(Code *c, uint64_t d) {
    frame(c, d);
    x(c, X64_LOAD_RAX_AT_R11);
    arm(c, A64_LDR_X0_AT_X17);
}
void transfer(Code *c, uint64_t d) {
    frame(c, d);
    x(c, X64_LOAD_RDX_AT_R11);
    arm(c, A64_LDR_X2_AT_X17);
}
void keep(Code *c) {
    x(c, X64_MOV_RDX_RAX);
    arm(c, A64_MOV_X2_X0);
}
void back(Code *c) {
    x(c, X64_MOV_RAX_RDX);
    arm(c, A64_MOV_X0_X2);
}
void write_slot(Code *c, uint64_t d) {
    keep(c);
    frame(c, d);
    x(c, X64_STORE_RDX_AT_R11);
    arm(c, A64_STR_X2_AT_X17);
}
void from_v(Code *c) {
    x(c, X64_MOV_R11_RAX);
    arm(c, A64_MOV_X17_X0);
}
void to_v(Code *c) {
    x(c, X64_MOV_RAX_R11);
    arm(c, A64_MOV_X0_X17);
}
void memaddr(Code *c) {
    x(c, X64_MOV_RAX_R11);
    arm(c, A64_MOV_X3_X17);
}
void access_mem(Code *c, size_t w, bool store) {
    unsigned i = w == 8 ? 3 : w == 4 ? 2 : w == 2 ? 1 : 0;
    static const uint32_t load[] = {X64_LOAD_U8_AT_RAX, X64_LOAD_U16_AT_RAX, X64_LOAD_EAX_AT_RAX,
                                    X64_LOAD_RAX_AT_RAX},
                          save[] = {X64_STORE_DL_AT_RAX, X64_STORE_DX_AT_RAX, X64_STORE_EDX_AT_RAX,
                                    X64_STORE_RDX_AT_RAX};
    x(c, store ? save[i] : load[i]);
    arm(c, (store ? A64_STRB_W2_AT_X3 : A64_LDRB_W0_AT_X3) | (i << 30));
}
void norm(Code *c, size_t w, bool sign) {
    if (w == 8) {
        return;
    }
    if (sign) {
        if (w != 4) {
            x(c, w == 1 ? X64_MOVSX_EAX_AL : X64_MOVSX_EAX_AX);
        }
        x(c, X64_CDQE);
        arm(c, A64_SBFM_X0_X0 | ((uint32_t)(w * 8 - 1) << 10));
    } else {
        x(c, w == 1 ? X64_MOVZX_EAX_AL : w == 2 ? X64_MOVZX_EAX_AX : X64_MOV_EAX_EAX);
        arm(c, w == 1 ? A64_UXTB_W0_W0 : w == 2 ? A64_UXTH_W0_W0 : A64_MOV_W0_W0);
    }
}
void two(Code *c, uint64_t a, uint64_t b, size_t w, bool sign, bool shift) {
    if (sign && !shift) {
        read_slot(c, b);
        norm(c, w, true);
        keep(c);
    } else {
        transfer(c, b);
    }
    read_slot(c, a);
    if (sign) {
        norm(c, w, true);
    }
    right_operand(c);
}
void arithmetic_op(Code *c, const char *s) {
    static const struct {
        const char *s;
        uint32_t x, a;
    } ops[] = {
        {"add", X64_ADD_RAX_RCX, A64_ADD_X0_X0_X1}, {"sub", X64_SUB_RAX_RCX, A64_SUB_X0_X0_X1},
        {"mul", X64_MUL_RCX, A64_MUL_X0_X0_X1},     {"and", X64_AND_RAX_RCX, A64_AND_X0_X0_X1},
        {"or", X64_OR_RAX_RCX, A64_ORR_X0_X0_X1},   {"xor", X64_XOR_RAX_RCX, A64_EOR_X0_X0_X1},
        {"shl", X64_SHL_RAX_CL, A64_LSL_X0_X0_X1},  {"lshr", X64_SHR_RAX_CL, A64_LSR_X0_X0_X1},
        {"ashr", X64_SAR_RAX_CL, A64_ASR_X0_X0_X1}, {"neg", X64_NEG_RAX, A64_NEG_X0_X0},
        {"not", X64_NOT_RAX, A64_MVN_X0_X0}};
    for (size_t j = 0; j < sizeof ops / sizeof *ops; j++) {
        if (same(s, ops[j].s)) {
            x(c, ops[j].x);
            arm(c, ops[j].a);
            return;
        }
    }
    bool sign = s[0] == 's', rem = s[1] == 'r';
    x(c, sign ? X64_CQO : X64_XOR_EDX_EDX);
    x(c, sign ? X64_IDIV_RCX : X64_DIV_RCX);
    if (rem) {
        x(c, X64_MOV_RAX_RDX);
    }
    arm(c, (sign ? A64_SDIV_X0_X0_X1 : A64_UDIV_X0_X0_X1) | (rem ? 2 : 0));
    if (rem) {
        arm(c, A64_MSUB_X0_X2_X1_X0);
    }
}
void comparison(Code *c, const char *s) {
    static const char *const names[] = {"eq",  "ne",  "slt", "sle", "sgt",
                                        "sge", "ult", "ule", "ugt", "uge"};
    static const unsigned k[] = {4, 5, 12, 14, 15, 13, 2, 6, 7, 3},
                          cc[] = {0, 1, 11, 13, 12, 10, 3, 9, 8, 2};
    for (size_t j = 0; j < 10; j++) {
        if (same(s, names[j])) {
            x(c, X64_CMP_RAX_RCX);
            x(c, X64_SETCC_AL | (k[j] << 8));
            x(c, X64_MOVZX_EAX_AL);
            arm(c, A64_CMP_X0_X1);
            arm(c, A64_CSET_X0 | ((cc[j] ^ 1) << 12));
            return;
        }
    }
    fail(c->c, NULL, "invalid predicate");
}
void prolog(Code *c) {
    enum { STACK_PROBE_STRIDE = 4096 };
    if (c->f->depth % STACK_ALIGNMENT) {
        fail(c->c, NULL, "misaligned stack frame");
    }
    arm(c, A64_STP_FP_LR_PRE);
    arm(c, A64_MOV_X29_SP);
    arm(c, A64_MOV_X17_X8);
    x(c, X64_PUSH_RBP);
    x(c, X64_MOV_RBP_RSP);
    x(c, X64_MOV_R11_RCX);
    for (size_t n = c->f->depth; n;) {
        size_t z = n > STACK_PROBE_STRIDE ? STACK_PROBE_STRIDE : n;
        n -= z;
        kx(c, z);
        x(c, X64_SUB_RSP_RAX);
        x(c, X64_MOV_RAX_RSP);
        x(c, X64_STORE_RDX_AT_RAX);
        ka(c, 15, z);
        arm(c, A64_SUB_SP_SP_X15);
        arm(c, A64_STR_XZR_AT_SP);
    }
    arm(c, A64_MOV_X8_X17);
}
void epilog(Code *c) {
    x(c, X64_MOV_RSP_RBP);
    x(c, X64_POP_RBP);
    arm(c, A64_MOV_SP_X29);
    arm(c, A64_LDP_FP_LR_POST);
    bare_return(c);
}
