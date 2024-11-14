#include <stdint.h>

#define ANNOTATE(str) __attribute__((annotate(str)))

/* Provides the size of the `--temp-vector-block=vmem` field. */
struct CPUArchState {
    uint8_t vmem[1024];
} env;

ANNOTATE("ptr-to-vector: 0")
void helper_vec_splat_reg(void *restrict d, uint8_t imm) {
    for (int i = 0; i < 32; ++i) {
        ((uint8_t *)d)[i] = imm;
    }
}

ANNOTATE("immediate: 1")
ANNOTATE("ptr-to-vector: 0")
void helper_vec_splat_imm(void *restrict d, uint8_t imm) {
    for (int i = 0; i < 32; ++i) {
        ((uint8_t *)d)[i] = imm;
    }
}

ANNOTATE("ptr-to-vector: 0, 1, 2")
void helper_vec_add(void *restrict d, void *restrict a, void *restrict b) {
    for (int i = 0; i < 32; ++i) {
        ((uint8_t *)d)[i] = ((uint8_t *)a)[i] + ((uint8_t *)b)[i];
    }
}

ANNOTATE("ptr-to-vector: 0, 1, 2")
void helper_vec_add32(void *restrict d, void *restrict a, void *restrict b) {
    for (int i = 0; i < 32; ++i) {
        ((uint32_t *)d)[i] = ((uint32_t *)a)[i] + ((uint32_t *)b)[i];
    }
}

/*
 * Carry-less multiplication, the loop is vectorized into a single vector
 * operation followed by a `llvm.vector.reduce.xor`.
 */
uint64_t helper_vec_reduce_clmul(uint64_t x) {
    uint64_t prod = 0;
    for (int i = 0; i < 32; i++) {
        if ((x >> i) & 1) {
            prod ^= x << i;
        }
    }
    return prod;
}

ANNOTATE("ptr-to-vector: 0, 1")
uint32_t helper_vec_reduce_add32(void *restrict a, void *restrict b) {
    uint32_t sum = 0;
    for (int i = 0; i < 32; ++i) {
        sum += ((uint32_t *)a)[i] ^ ((uint32_t *)b)[i];
    }
    return sum;
}

typedef uint8_t vec8x32 __attribute__((vector_size(32)));
typedef uint16_t vec16x64 __attribute__((vector_size(128)));
typedef uint32_t vec32x32 __attribute__((vector_size(128)));

/*
 * Reductions of vectors computed by the helper, folded in place down to 8
 * bytes followed by scalar operations on the remaining elements.
 */
ANNOTATE("ptr-to-vector: 0, 1")
uint8_t helper_vec_reduce_or8(vec8x32 *restrict a, vec8x32 *restrict b) {
    return __builtin_reduce_or(*a & *b);
}

ANNOTATE("ptr-to-vector: 0, 1")
uint16_t helper_vec_reduce_and16(vec16x64 *restrict a, vec16x64 *restrict b) {
    return __builtin_reduce_and(*a + *b);
}

/*
 * Reductions are emitted in place on their operand, reducing an input vector
 * directly would clobber the argument.  Expected to fail translation and not
 * appear in the output.
 */

ANNOTATE("ptr-to-vector: 0")
uint32_t helper_vec_reduce_add32_arg(vec32x32 *restrict a) {
    return __builtin_reduce_add(*a);
}
