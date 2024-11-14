#include <stdint.h>

#define ANNOTATE(str) __attribute__((annotate(str)))

/* Simple arithmetic */
uint32_t helper_add(uint32_t a, uint32_t b) { return a + b; }

/* Control flow reducable to conditinal move */
uint32_t helper_cmov(uint32_t c0, uint32_t c1, uint32_t a, uint32_t b) {
    if (c0 < c1) {
        return a;
    } else {
        return b;
    }
}

/* Conditional move of immediates, folded to a C ternary */
ANNOTATE("immediate: 0") uint32_t helper_cmov_imm(uint32_t imm) {
    return imm > 31 ? 0 : imm;
}

/* Signed comparisons of values narrower than their TCG size */
uint32_t helper_slt8(int8_t a, int8_t b) { return a < b; }

ANNOTATE("immediate: 0") uint32_t helper_slt8_imm_lhs(int8_t imm, int8_t a) {
    return imm < a;
}

ANNOTATE("immediate: 1") uint32_t helper_slt8_imm_rhs(int8_t a, int8_t imm) {
    return a < imm;
}
