/* SPDX-License-Identifier: Apache-2.0 */
#include "dualcc/packet.h"
#include "encoding.h"
static bool allowed(uint32_t w) {
    static const uint32_t fixed[] = {A64_ADR_X17_PC,      A64_ADR_X30_CONTINUATION,
                                     A64_ADD_X17_X17_X15, A64_ADD_X17_X29_X15,
                                     A64_MOV_SP_X2,       A64_MOV_SP_X29,
                                     A64_MOV_X0_SP,       A64_MOV_X29_SP,
                                     A64_LDP_FP_LR_POST,  A64_STP_FP_LR_PRE,
                                     A64_MOV_X1_X0,       A64_MOV_X2_X0,
                                     A64_MOV_X17_X0,      A64_MOV_X0_X2,
                                     A64_MOV_X1_X2,       A64_MOV_X17_X8,
                                     A64_MOV_X0_X17,      A64_MOV_X2_X17,
                                     A64_MOV_X3_X17,      A64_MOV_X8_X17,
                                     A64_MOV_X0_X29,      A64_CBZ_X0_SKIP_JUMP,
                                     A64_SVC_0,           A64_BRK_0,
                                     A64_BR_X17,          A64_RET_X30,
                                     A64_LDR_X17_AT_X17,  A64_LDR_X29_AT_X17,
                                     A64_MSR_FPSR,        A64_MSR_FPCR,
                                     A64_MRS_FPSR,        A64_MRS_FPCR,
                                     A64_CMP_X0_X1,       A64_MSUB_X0_X2_X1_X0,
                                     A64_SUB_SP_SP_X15,   A64_STR_XZR_AT_SP,
                                     A64_UXTB_W0_W0,      A64_UXTH_W0_W0,
                                     A64_MOV_W0_W0,       A64_SXTB_X0_W0,
                                     A64_SXTH_X0_W0,      A64_SXTW_X0_W0,
                                     A64_ADD_X0_X0_X1,    A64_SUB_X0_X0_X1,
                                     A64_MUL_X0_X0_X1,    A64_AND_X0_X0_X1,
                                     A64_ORR_X0_X0_X1,    A64_EOR_X0_X0_X1,
                                     A64_LSL_X0_X0_X1,    A64_LSR_X0_X0_X1,
                                     A64_ASR_X0_X0_X1,    A64_NEG_X0_X0,
                                     A64_MVN_X0_X0,       A64_SDIV_X0_X0_X1,
                                     A64_UDIV_X0_X0_X1,   A64_SDIV_X2_X0_X1,
                                     A64_UDIV_X2_X0_X1};
    uint32_t r = w & 31, op = w & ~31u;
    if ((w & 0xff800000) == A64_MOVZ || (w & 0xff800000) == A64_MOVK) {
        return r == 0 || r == 1 || r == 8 || r == 15;
    }
    if (op == A64_STR_X0_AT_X17 || op == A64_LDR_X0_AT_X17) {
        return r <= 8 || w == A64_LDR_X17_AT_X17 || w == A64_LDR_X29_AT_X17;
    }
    if (op == A64_STR_Q0_AT_X17 || op == A64_LDR_Q0_AT_X17) {
        return r < 8;
    }
    if ((w & 0x3fffffff) == A64_STRB_W2_AT_X3 || (w & 0x3fffffff) == A64_LDRB_W0_AT_X3) {
        return true;
    }
    if ((w & ~0xf000u) == A64_CSET_X0) {
        return ((w >> 12) & 15) < 14;
    }
    for (size_t j = 0; j < sizeof fixed / sizeof *fixed; j++) {
        if (w == fixed[j]) {
            return true;
        }
    }
    return false;
}
void arm(Code *c, uint32_t word) {
    if (c->side != 1) {
        if (!allowed(word) || (c->live & (1u << 16))) {
            fail(c->c, NULL, "invalid A payload or clobber %x", word);
        }
        packet(c, 'A', ((uint64_t)word << 32) | PACKET_A_PREFIX, 8);
    }
}
void ka(Code *c, unsigned r, uint64_t v) {
    if (r != 0 && r != 1 && r != 8 && r != 15) {
        fail(c->c, NULL, "invalid constant register");
    }
    for (unsigned j = 0; j < 4; j++) {
        arm(c, (j ? A64_MOVK : A64_MOVZ) | (j << 21) | ((uint32_t)(v & 65535) << 5) | r);
        v >>= 16;
    }
}
