#include "qemu/osdep.h"
#include "qemu/log.h"
#include "cpu.h"
#include "tcg/tcg-op.h"
#include "tcg/tcg-op-gvec.h"
#include "tcg/tcg.h"
#include "tcg/tcg-global-mappings.h"
#include "exec/translation-block.h"
#include "scalar-21.h"

// i32 helper_add
void emit_add(TCGv_i32 tmp2, TCGv_i32 a, TCGv_i32 b) {
TCGv_i32 tmp3 = tcg_temp_new_i32();
tcg_gen_add_i32(tmp3, b, a);
tcg_gen_mov_i32(tmp2, tmp3);
}

// i32 helper_cmov
void emit_cmov(TCGv_i32 tmp5, TCGv_i32 c0, TCGv_i32 c1, TCGv_i32 a, TCGv_i32 b) {
TCGv_i32 tmp6 = tcg_temp_new_i32();
tcg_gen_movcond_i32(TCG_COND_LTU, tmp6, c0, c1, a, b);
tcg_gen_mov_i32(tmp5, tmp6);
}

