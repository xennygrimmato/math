// Exhaustive check of fp32->bf16 conversion paths in ggml (llama.cpp 115deee8).
//   ggml_ref   ggml/src/ggml-impl.h:702-715 ggml_compute_fp32_to_bf16 (scalar, all CPUs, and the
//              tail of ggml_fp32_to_bf16_row)
//   avx512bf16 ggml/src/ggml.c:509-517 ggml_fp32_to_bf16_row, AVX512-BF16 body (_mm512_cvtne2ps_pbh)
//              -- here: (a) scalar model of the SDM pseudocode (DAZ, RNE, NaN quieted),
//                       (b) the instruction itself on this CPU through our own intrinsics call.
// Reference: integer RNE written here; NaN -> (bits>>16)|0x40.
#include "common.h"
#include <immintrin.h>

static uint16_t ref_bf16(uint32_t u) {
    uint32_t a = u & 0x7fffffff;
    if (a > 0x7f800000) return (uint16_t)((u >> 16) | 0x40);
    uint32_t q = u >> 16, r = u & 0xffff;
    if (r > 0x8000 || (r == 0x8000 && (q & 1))) q++;
    return (uint16_t)q;                    // carry into exponent gives inf at the top: correct RNE
}
static uint16_t ggml_ref_bf16(float s) {   // transcription of ggml_compute_fp32_to_bf16
    uint32_t i = u_of(s);
    if ((i & 0x7fffffff) > 0x7f800000) return (uint16_t)((i >> 16) | 64);
    return (uint16_t)((i + (0x7fff + ((i >> 16) & 1))) >> 16);
}
static uint16_t model_vcvtneps2bf16(uint32_t u) {  // SDM: convert_fp32_to_bfloat16, DAZ always
    if ((u & 0x7f800000) == 0) u &= 0x80000000;   // denormal input treated as zero
    return ggml_ref_bf16(f_of(u));
}

int main(void) {
    long bad_ggml = 0, bad_model_hw = 0, bad_hw_ref = 0, hw_ref_sub = 0, hw_ref_other = 0;
    uint32_t first_hw_ref = 0xffffffffu;
    #pragma omp parallel reduction(+:bad_ggml,bad_model_hw,bad_hw_ref,hw_ref_sub,hw_ref_other)
    {
        uint32_t lf = 0xffffffffu;
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < NBLK; blk++)
            for (uint32_t k = 0; k < BLK; k += 32) {
                uint32_t uu[32]; for (int i = 0; i < 32; i++) uu[i] = ((uint32_t)blk << 20 | k) + i;
                __m512 lo, hi; memcpy(&lo, uu, 64); memcpy(&hi, uu + 16, 64);
                __m512bh r = _mm512_cvtne2ps_pbh(hi, lo);
                uint16_t hw[32]; memcpy(hw, &r, 64);
                for (int i = 0; i < 32; i++) {
                    uint32_t u = uu[i];
                    uint16_t R = ref_bf16(u), G = ggml_ref_bf16(f_of(u)), M = model_vcvtneps2bf16(u);
                    if (G != R) bad_ggml++;
                    if (M != hw[i]) bad_model_hw++;
                    if (hw[i] != R) { bad_hw_ref++; if ((u & 0x7f800000) == 0) hw_ref_sub++; else hw_ref_other++; if (u < lf) lf = u; }
                }
            }
        #pragma omp critical
        if (lf < first_hw_ref) first_hw_ref = lf;
    }
    printf("fp32->bf16 over all 2^32 inputs, bitwise including NaN payloads:\n");
    printf("  ggml_compute_fp32_to_bf16 vs integer RNE ref:        %ld mismatches\n", bad_ggml);
    printf("  SDM model of vcvtne2ps2bf16 vs the instruction here: %ld mismatches\n", bad_model_hw);
    printf("  vcvtne2ps2bf16 (ggml_fp32_to_bf16_row AVX512-BF16 body) vs ref: %ld mismatches"
           " (%ld with fp32-subnormal input, %ld other); first 0x%08x\n", bad_hw_ref, hw_ref_sub, hw_ref_other, first_hw_ref);
    long expect = 2L * (0x7fffff - 0x8000);
    printf("  expected count if the only difference is DAZ on subnormals whose RNE result is nonzero: %ld\n", expect);
    uint32_t w = 0x007fffffu;  // largest subnormal
    printf("  witness: x=0x%08x (%a): ref 0x%04x, AVX512-BF16 0x%04x\n", w, f_of(w), ref_bf16(w), model_vcvtneps2bf16(w));
    // bf16 -> fp32: shift (ggml-impl.h:685-692 and the AVX2/AVX-512 rows, ggml-cpu.c:3744-3770): exact by construction
    long bad16 = 0;
    for (uint32_t h = 0; h < 65536; h++) { uint32_t f = h << 16; if (ref_bf16(f) != h && !(((h & 0x7f80) == 0x7f80) && (h & 0x7f) && !(h & 0x40))) bad16++; }
    printf("bf16->fp32->bf16 round trip over 65536 inputs (sNaN excluded: they come back quieted): %ld mismatches\n", bad16);
    return 0;
}
