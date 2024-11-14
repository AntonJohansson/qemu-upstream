#include "qemu/osdep.h"
#include "qemu/log.h"
#include "cpu.h"
#include "translate.h"
#include "tcg/tcg-op.h"
#include "tcg/tcg-op-gvec.h"
#include "tcg/tcg.h"
#include "tcg/tcg-global-mappings.h"

#include "vector.h"

typedef struct VectorMem {
    uint32_t allocated;
} VectorMem;

static TCGv_ptr temp_new_gvec(VectorMem *mem, uint32_t size)
{
    uint32_t off = ROUND_UP(mem->allocated, size);
    g_assert(off + size <= STRUCT_SIZEOF_FIELD(CPUArchState, vmem));
    mem->allocated = off + size;
    TCGv_ptr ptr = tcg_temp_new_ptr();
    tcg_gen_addi_ptr(ptr, tcg_env, offsetof(CPUArchState, vmem) + off);
    return ptr;
}
/* void helper_vec_splat_reg */
void emit_vec_splat_reg(TCGv_ptr d, TCGv_i32 imm)
{
tcg_gen_gvec_dup_i32_var(MO_8, d, 0, 32ull, 32ull, imm);
}

/* void helper_vec_splat_imm */
void emit_vec_splat_imm(TCGv_ptr d, uint8_t imm)
{
tcg_gen_gvec_dup_imm_var(MO_8, d, 0, 32ull, 32ull, imm);
}

/* void helper_vec_add */
void emit_vec_add(TCGv_ptr d, TCGv_ptr a, TCGv_ptr b)
{
tcg_gen_gvec_add_var(MO_8, d, 0, b, 0, a, 0, 32, 32);
}

/* void helper_vec_add32 */
void emit_vec_add32(TCGv_ptr d, TCGv_ptr a, TCGv_ptr b)
{
tcg_gen_gvec_add_var(MO_32, d, 0, b, 0, a, 0, 128, 128);
}

/* i64 helper_vec_reduce_clmul */
void emit_vec_reduce_clmul(TCGv_i64 tmp5, TCGv_i64 x)
{
VectorMem mem = {0};
TCGv_ptr vec8 = temp_new_gvec(&mem, 256);
tcg_gen_gvec_dup_i64_var(MO_64, vec8, 0, 256, 256, x);
TCGv_ptr vec6 = temp_new_gvec(&mem, 256);
static const uint64_t vec6_data[] = {1ull, 2ull, 4ull, 8ull, 16ull, 32ull, 64ull, 128ull, 256ull, 512ull, 1024ull, 2048ull, 4096ull, 8192ull, 16384ull, 32768ull, 0x10000, 0x20000, 0x40000, 0x80000, 0x100000, 0x200000, 0x400000, 0x800000, 0x1000000, 0x2000000, 0x4000000, 0x8000000, 0x10000000, 0x20000000, 0x40000000, 0x80000000};
tcg_gen_gvec_mov_var(MO_64, vec6, 0, tcg_constant_ptr(vec6_data), 0, 256, 256);
TCGv_ptr vec9 = temp_new_gvec(&mem, 256);
tcg_gen_gvec_and_var(MO_64, vec9, 0, vec8, 0, vec6, 0, 256, 256);
TCGv_ptr vec7 = temp_new_gvec(&mem, 256);
tcg_gen_gvec_dup_imm_var(MO_64, vec7, 0, 256, 256, 0ll);
tcg_gen_gvec_cmp_var(TCG_COND_EQ, MO_64, vec6, 0, vec9, 0, vec7, 0, 256, 256);
static const uint64_t vec9_data[] = {0ll, 1ull, 2ull, 3ull, 4ull, 5ull, 6ull, 7ull, 8ull, 9ull, 10ull, 11ull, 12ull, 13ull, 14ull, 15ull, 16ull, 17ull, 18ull, 19ull, 20ull, 21ull, 22ull, 23ull, 24ull, 25ull, 26ull, 27ull, 28ull, 29ull, 30ull, 31ull};
tcg_gen_gvec_mov_var(MO_64, vec9, 0, tcg_constant_ptr(vec9_data), 0, 256, 256);
tcg_gen_gvec_shlv_var(MO_64, vec8, 0, vec8, 0, vec9, 0, 256, 256);
tcg_gen_gvec_bitsel_var(MO_64, vec6, 0, vec6, 0, vec7, 0, vec8, 0, 256, 256);
tcg_gen_gvec_xor_var(MO_64, vec6, 0, vec6, 0, vec6, 128, 128, 128);
tcg_gen_gvec_xor_var(MO_64, vec6, 0, vec6, 0, vec6, 64, 64, 64);
tcg_gen_gvec_xor_var(MO_64, vec6, 0, vec6, 0, vec6, 32, 32, 32);
tcg_gen_gvec_xor_var(MO_64, vec6, 0, vec6, 0, vec6, 16, 16, 16);
tcg_gen_gvec_xor_var(MO_64, vec6, 0, vec6, 0, vec6, 8, 8, 8);
tcg_gen_ld_i64(tmp5, vec6, 0);
}

/* i32 helper_vec_reduce_add32 */
void emit_vec_reduce_add32(TCGv_i32 tmp2, TCGv_ptr a, TCGv_ptr b)
{
VectorMem mem = {0};
TCGv_ptr vec3 = temp_new_gvec(&mem, 128);
tcg_gen_gvec_xor_var(MO_32, vec3, 0, b, 0, a, 0, 128, 128);
tcg_gen_gvec_add_var(MO_32, vec3, 0, vec3, 0, vec3, 64, 64, 64);
tcg_gen_gvec_add_var(MO_32, vec3, 0, vec3, 0, vec3, 32, 32, 32);
tcg_gen_gvec_add_var(MO_32, vec3, 0, vec3, 0, vec3, 16, 16, 16);
tcg_gen_gvec_add_var(MO_32, vec3, 0, vec3, 0, vec3, 8, 8, 8);
tcg_gen_ld_i32(tmp2, vec3, 0);
TCGv_i32 tmp9 = tcg_temp_new_i32();
tcg_gen_ld_i32(tmp9, vec3, 4);
tcg_gen_add_i32(tmp2, tmp2, tmp9);
}

/* i8 helper_vec_reduce_or8 */
void emit_vec_reduce_or8(TCGv_i32 tmp2, TCGv_ptr a, TCGv_ptr b)
{
VectorMem mem = {0};
TCGv_ptr vec3 = temp_new_gvec(&mem, 32);
tcg_gen_gvec_and_var(MO_8, vec3, 0, b, 0, a, 0, 32, 32);
tcg_gen_gvec_or_var(MO_8, vec3, 0, vec3, 0, vec3, 16, 16, 16);
tcg_gen_gvec_or_var(MO_8, vec3, 0, vec3, 0, vec3, 8, 8, 8);
tcg_gen_ld8u_i32(tmp2, vec3, 0);
TCGv_i32 tmp7 = tcg_temp_new_i32();
tcg_gen_ld8u_i32(tmp7, vec3, 1);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
tcg_gen_ld8u_i32(tmp7, vec3, 2);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
tcg_gen_ld8u_i32(tmp7, vec3, 3);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
tcg_gen_ld8u_i32(tmp7, vec3, 4);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
tcg_gen_ld8u_i32(tmp7, vec3, 5);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
tcg_gen_ld8u_i32(tmp7, vec3, 6);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
tcg_gen_ld8u_i32(tmp7, vec3, 7);
tcg_gen_or_i32(tmp2, tmp2, tmp7);
}

/* i16 helper_vec_reduce_and16 */
void emit_vec_reduce_and16(TCGv_i32 tmp2, TCGv_ptr a, TCGv_ptr b)
{
VectorMem mem = {0};
TCGv_ptr vec3 = temp_new_gvec(&mem, 128);
tcg_gen_gvec_add_var(MO_16, vec3, 0, b, 0, a, 0, 128, 128);
tcg_gen_gvec_and_var(MO_16, vec3, 0, vec3, 0, vec3, 64, 64, 64);
tcg_gen_gvec_and_var(MO_16, vec3, 0, vec3, 0, vec3, 32, 32, 32);
tcg_gen_gvec_and_var(MO_16, vec3, 0, vec3, 0, vec3, 16, 16, 16);
tcg_gen_gvec_and_var(MO_16, vec3, 0, vec3, 0, vec3, 8, 8, 8);
tcg_gen_ld16u_i32(tmp2, vec3, 0);
TCGv_i32 tmp9 = tcg_temp_new_i32();
tcg_gen_ld16u_i32(tmp9, vec3, 2);
tcg_gen_and_i32(tmp2, tmp2, tmp9);
tcg_gen_ld16u_i32(tmp9, vec3, 4);
tcg_gen_and_i32(tmp2, tmp2, tmp9);
tcg_gen_ld16u_i32(tmp9, vec3, 6);
tcg_gen_and_i32(tmp2, tmp2, tmp9);
}

