/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/packet.h"
#include "encoding.h"
#include <inttypes.h>
void packet(Code *c, char family, uint64_t bits, size_t n) {
    if ((family == 'P' && (c->live & ((1u << 12) | (1u << 16)))) ||
        (family == 'C' && (c->live & (1u << 16)))) {
        fail(c->c, NULL, "packet would overwrite live Arm value");
    }
    size_t p = c->pc;
    c->pc = add_size(c->c, p, n);
    if ((p & 3) || (n != 4 && n != 8)) {
        fail(c->c, NULL, "invalid packet boundary");
    }
    if (!c->output) {
        return;
    }
    if (p < c->start || c->pc > c->limit) {
        fail(c->c, NULL, "text length changed");
    }
    if (c->dump) {
        fprintf(c->dump, "[\"packet\",\"%016" PRIx64 "\",\"%c\",\"", (uint64_t)p, family);
    }
    for (size_t j = 0; j < n; j++) {
        unsigned char byte = (unsigned char)bits;
        bits >>= 8;
        c->text[p - c->start + j] = byte;
        if (c->dump) {
            fprintf(c->dump, "%02x", (unsigned)byte);
        }
    }
    if (c->dump) {
        fputs("\"]\n", c->dump);
        c->lines++;
    }
}
void k(Code *c, uint64_t v) {
    kx(c, v);
    ka(c, 0, v);
}
void address(Code *c, uint64_t t) {
    size_t p = c->pc;
    kx(c, t - (p + 75 - PACKET_P_DISPLACEMENT));
    packet(c, 'P', PACKET_P, 8);
    x(c, X64_ADD_R11_RAX);
    arm(c, A64_ADR_X17_PC);
    ka(c, 15, t - (p + 84));
    arm(c, A64_ADD_X17_X17_X15);
    if (c->pc - p != 128) {
        fail(c->c, NULL, "invalid address expansion");
    }
}
void jump_ptr(Code *c) {
    arm(c, A64_BR_X17);
    x(c, X64_JMP_R11);
}
void jump_to(Code *c, size_t pc) {
    address(c, pc);
    jump_ptr(c);
}
void conditional_jump(Code *c, size_t yes, size_t no) {
    address(c, yes);
    back(c);
    x(c, X64_TEST_RAX_RAX);
    arm(c, A64_CBZ_X0_SKIP_JUMP);
    x(c, X64_JZ_SKIP_JUMP);
    jump_ptr(c);
    jump_to(c, no);
}
void trap(Code *c) {
    arm(c, A64_BRK_0);
    x(c, X64_UD2);
}
void bare_return(Code *c) {
    arm(c, A64_RET_X30);
    x(c, X64_RET);
}
void stage(Code *c) {
    x(c, X64_MOV_RAX_RBP);
    x(c, X64_MOV_RDX_RAX);
    x(c, X64_XOR_EAX_EAX);
    x(c, X64_MOV_AL_112);
    x(c, X64_SUB_RDX_RAX);
    x(c, X64_STORE_R11_AT_RDX);
    arm(c, A64_MOV_X2_X17);
    ka(c, 15, -120);
    arm(c, A64_ADD_X17_X29_X15);
    arm(c, A64_STR_X2_AT_X17);
}
void invoke(Code *c) {
    ka(c, 15, -120);
    arm(c, A64_ADD_X17_X29_X15);
    arm(c, A64_LDR_X17_AT_X17);
    size_t start = c->pc;
    arm(c, A64_ADR_X30_CONTINUATION);
    arm(c, A64_BR_X17);
    packet(c, 'C', PACKET_C, 4);
    if (c->pc - start != 20) {
        fail(c->c, NULL, "call continuation mismatch");
    }
    c->live = 0;
}
static void emit_syscall(Code *c, const Sys *s) {
    kx(c, s->x);
    ka(c, 8, s->a);
    arm(c, A64_SVC_0);
    if (s->count >= 4) {
        x(c, X64_MOV_R10_R11);
    }
    x(c, X64_SYSCALL);
}
void do_sys(Code *c, const char *key) {
    size_t id = syscall_index(key);
    if (id == syscall_count) {
        fail(c->c, NULL, "unknown syscall %s", key);
    }
    emit_syscall(c, &syscalls[id]);
}
void sys_op(Code *c, Ins *i) {
    const Sys *s = &syscalls[i->value];
    bool open = same(s->key, "openat");
    if (open) {
        open_flags(c, slot(arg(i, 2)));
    }
    static const unsigned loads[] = {X64_LOAD_RDI_AT_RAX, X64_LOAD_RSI_AT_RAX, X64_LOAD_RDX_AT_RAX,
                                     X64_LOAD_R11_AT_RAX, X64_LOAD_R8_AT_RAX,  X64_LOAD_R9_AT_RAX};
    for (unsigned j = 0; j < s->count; j++) {
        kx(c, slot(arg(i, j)));
        x(c, X64_ADD_RAX_RBP);
        x(c, loads[j]);
    }
    for (unsigned j = 0; j < s->count; j++) {
        unsigned z = same(s->key, "clone") && j >= 3 ? 7 - j : j;
        ka(c, 15, open && j == 2 ? (uint64_t)-8 : slot(arg(i, z)));
        arm(c, A64_ADD_X17_X29_X15);
        arm(c, A64_LDR_X0_AT_X17 + j);
    }
    emit_syscall(c, s);
    write_reg(c, i->d);
}
