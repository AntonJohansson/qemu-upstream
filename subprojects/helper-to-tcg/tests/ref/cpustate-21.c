#include "qemu/osdep.h"
#include "qemu/log.h"
#include "cpu.h"
#include "tcg/tcg-op.h"
#include "tcg/tcg-op-gvec.h"
#include "tcg/tcg.h"
#include "tcg/tcg-global-mappings.h"
#include "exec/translation-block.h"
#include "cpustate-21.h"

extern TCGv_i32 tcg_regs[32];
extern TCGv_i32 tcg_a[8];
extern TCGv_i32 tcg_field;
// i32 helper_reg
void emit_reg(TCGv_i32 tmp5, TCGv_ptr env, uint32_t i) {
TCGv_i32 tmp6 = tcg_temp_new_i32();
tcg_gen_mov_i32(tmp6, tcg_regs[((uint64_t) (uint32_t) i)]);
tcg_gen_mov_i32(tmp5, tmp6);
}

// i32 helper_data_a
void emit_data_a(TCGv_i32 tmp6, TCGv_ptr env, uint32_t i) {
TCGv_i32 tmp7 = tcg_temp_new_i32();
tcg_gen_mov_i32(tmp7, tcg_a[((uint64_t) (uint32_t) i)]);
tcg_gen_mov_i32(tmp6, tmp7);
}

// i32 helper_single_mapped
void emit_single_mapped(TCGv_i32 tmp4, TCGv_ptr env) {
TCGv_i32 tmp5 = tcg_temp_new_i32();
tcg_gen_mov_i32(tmp5, tcg_field);
tcg_gen_mov_i32(tmp4, tmp5);
}

// i32 helper_unmapped
void emit_unmapped(TCGv_i32 tmp2, TCGv_ptr env) {
TCGv_ptr ptr4 = tcg_temp_new_ptr();
tcg_gen_addi_ptr(ptr4, env, 128ull);
TCGv_i32 tmp3 = tcg_temp_new_i32();
tcg_gen_ld_i32(tmp3, ptr4, 0);
tcg_gen_mov_i32(tmp2, tmp3);
}

