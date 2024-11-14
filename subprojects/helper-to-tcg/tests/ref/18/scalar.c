#include "qemu/osdep.h"
#include "qemu/log.h"
#include "cpu.h"
#include "translate.h"
#include "tcg/tcg-op.h"
#include "tcg/tcg-op-gvec.h"
#include "tcg/tcg.h"
#include "tcg/tcg-global-mappings.h"

#include "scalar.h"

/* i32 helper_add */
void emit_add(TCGv_i32 tmp2, TCGv_i32 a, TCGv_i32 b)
{
tcg_gen_add_i32(tmp2, b, a);
}

/* i32 helper_cmov */
void emit_cmov(TCGv_i32 tmp5, TCGv_i32 c0, TCGv_i32 c1, TCGv_i32 a, TCGv_i32 b)
{
tcg_gen_movcond_i32(TCG_COND_LTU, tmp5, c0, c1, a, b);
}

/* i32 helper_cmov_imm */
void emit_cmov_imm(TCGv_i32 tmp6, uint32_t imm)
{
tcg_gen_movi_i32(tmp6, ((imm > 31) ? 0 : imm));
}

/* i32 helper_slt8 */
void emit_slt8(TCGv_i32 tmp2, TCGv_i32 a, TCGv_i32 b)
{
TCGv_i32 tmp3 = tcg_temp_new_i32();
tcg_gen_ext8s_i32(tmp3, a);
TCGv_i32 tmp4 = tcg_temp_new_i32();
tcg_gen_ext8s_i32(tmp4, b);
tcg_gen_setcond_i32(TCG_COND_LT, tmp2, tmp3, tmp4);
}

/* i32 helper_slt8_imm_lhs */
void emit_slt8_imm_lhs(TCGv_i32 tmp2, uint8_t imm, TCGv_i32 a)
{
TCGv_i32 tmp4 = tcg_temp_new_i32();
tcg_gen_ext8s_i32(tmp4, a);
tcg_gen_setcond_i32(TCG_COND_LT, tmp2, tcg_constant_i32(((int32_t)(int8_t)imm)), tmp4);
}

/* i32 helper_slt8_imm_rhs */
void emit_slt8_imm_rhs(TCGv_i32 tmp2, TCGv_i32 a, uint8_t imm)
{
TCGv_i32 tmp3 = tcg_temp_new_i32();
tcg_gen_ext8s_i32(tmp3, a);
tcg_gen_setcondi_i32(TCG_COND_LT, tmp2, tmp3, ((int32_t)(int8_t)imm));
}

