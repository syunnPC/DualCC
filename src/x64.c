/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/packet.h"
#include "encoding.h"
static bool allowed(uint32_t op) {
    static const uint32_t fixed[] = {X64_XOR_EAX_EAX,
                                     X64_MOV_CL_8,
                                     X64_SHL_RAX_CL,
                                     X64_ADD_R11_RAX,
                                     X64_MOV_R11_RAX,
                                     X64_ADD_R11_RBP,
                                     X64_ADD_R11_RSP,
                                     X64_PUSH_RBP,
                                     X64_MOV_RBP_RSP,
                                     X64_MOV_R11_RCX,
                                     X64_SUB_RSP_RAX,
                                     X64_MOV_RAX_RSP,
                                     X64_STORE_RDX_AT_RAX,
                                     X64_MOV_RSP_RBP,
                                     X64_POP_RBP,
                                     X64_ADD_RAX_RCX,
                                     X64_SUB_RAX_RCX,
                                     X64_AND_RAX_RCX,
                                     X64_OR_RAX_RCX,
                                     X64_XOR_RAX_RCX,
                                     X64_NEG_RAX,
                                     X64_NOT_RAX,
                                     X64_MUL_RCX,
                                     X64_XOR_EDX_EDX,
                                     X64_DIV_RCX,
                                     X64_CQO,
                                     X64_IDIV_RCX,
                                     X64_MOV_RAX_RDX,
                                     X64_SHR_RAX_CL,
                                     X64_SAR_RAX_CL,
                                     X64_MOVZX_EAX_AL,
                                     X64_MOVZX_EAX_AX,
                                     X64_MOV_EAX_EAX,
                                     X64_MOVSX_EAX_AL,
                                     X64_MOVSX_EAX_AX,
                                     X64_CDQE,
                                     X64_CMP_RAX_RCX,
                                     X64_MOV_RAX_R11,
                                     X64_LOAD_U8_AT_RAX,
                                     X64_LOAD_U16_AT_RAX,
                                     X64_LOAD_EAX_AT_RAX,
                                     X64_LOAD_RAX_AT_RAX,
                                     X64_STORE_DL_AT_RAX,
                                     X64_STORE_DX_AT_RAX,
                                     X64_STORE_EDX_AT_RAX,
                                     X64_STMXCSR_AT_RAX,
                                     X64_LDMXCSR_AT_RAX,
                                     X64_JMP_R11,
                                     X64_TEST_RAX_RAX,
                                     X64_JZ_SKIP_JUMP,
                                     X64_MOV_RAX_RBP,
                                     X64_MOV_RDX_RAX,
                                     X64_SUB_RDX_RAX,
                                     X64_STORE_R11_AT_RDX,
                                     X64_RET,
                                     X64_SYSCALL,
                                     X64_MOV_R10_R11,
                                     X64_LOAD_RAX_AT_R11,
                                     X64_LOAD_RDX_AT_R11,
                                     X64_MOV_RCX_RDX,
                                     X64_STORE_RDX_AT_R11,
                                     X64_ADD_RAX_RBP,
                                     X64_LOAD_RBP_AT_R11,
                                     X64_MOV_RSP_RDX,
                                     X64_LOAD_R11_AT_R11,
                                     X64_UD2,
                                     X64_MOV_RDI_RAX,
                                     X64_MOV_RCX_RAX,
                                     X64_MOV_RSI_RSP,
                                     X64_MOV_RAX_RDI,
                                     X64_MOV_RSI_RAX,
                                     X64_MOV_RAX_RCX,
                                     X64_MOV_RDI_RDX,
                                     X64_MOV_RDX_RSP,
                                     X64_ADD_RAX_RDX,
                                     X64_LOAD_RCX_AT_R11,
                                     X64_MOV_RCX_RDI,
                                     X64_MOV_RAX_R8,
                                     X64_MOV_RAX_R9,
                                     X64_MOV_RDX_RBP};
    if ((op >> 8) == 0xb0 || (op & 0xfff0ff) == X64_SETCC_AL) {
        return true;
    }
    if (!(op & 0xc7)) {
        switch (op >> 8) {
            case 0x4889:
            case 0x488b:
            case 0x4c89:
            case 0x4c8b:
            case 0x0f10:
            case 0x0f11:
            case 0xf20f10:
            case 0xf20f11:
                return true;
            default:
                break;
        }
    }
    for (size_t j = 0; j < sizeof fixed / sizeof *fixed; j++) {
        if (op == fixed[j]) {
            return true;
        }
    }
    return false;
}
void x(Code *c, uint32_t op) {
    if (c->side == 2) {
        return;
    }
    if (!allowed(op)) {
        fail(c->c, NULL, "invalid X payload %x", op);
    }
    uint64_t bits = X64_NOP;
    size_t n = op > 0xffffff ? 8 : 4;
    for (size_t j = 1; j < n; j++) {
        bits = (bits << 8) | (op ? op & 255 : X64_NOP);
        op >>= 8;
    }
    unsigned rd = bits & 31;
    if ((rd != 1 && rd != 6 && (rd < 8 || rd > 16)) || (c->live & (1u << rd)) ||
        (n == 8 && (c->live & (1u << 15)))) {
        fail(c->c, NULL, "live Arm register clobber");
    }
    packet(c, 'X', bits, n);
}
void kx(Code *c, uint64_t v) {
    x(c, X64_XOR_EAX_EAX);
    x(c, X64_MOV_CL_8);
    for (int j = 7; j >= 0; j--) {
        if (j != 7) {
            x(c, X64_SHL_RAX_CL);
        }
        x(c, X64_MOV_AL_IMM8 | ((v >> (j * 8)) & 255));
    }
}
