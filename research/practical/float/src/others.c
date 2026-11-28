// fp16 / bf16 conversions of two other runtimes, exhaustive over all 2^32 (fp32->x) and 2^16 (x->fp32).
// Models are ours, transcribed from:
//   ncnn  e8a008917ed6e477b14abf48ccb3a95fe6a778f6  src/mat.cpp float32_to_float16 / float16_to_float32,
//         src/mat.h float32_to_bfloat16 ((u + 0x8000) >> 16) / bfloat16_to_float32
//   XNNPACK 4c8a38ea120c01b5970f9b86371c25f3695828c6  src/xnnpack/math.h math_cvt_bf16_fp32 / math_cvt_fp32_bf16;
//         src/xnnpack/fp16.h fp16_ieee_from_fp32_value / fp16_ieee_to_fp32_value (same algorithm as ggml's
//         portable path; checked line by line, so the ggml result in f16.c applies)
#include "common.h"

static uint16_t ref_f16(uint32_t x) {          // same integer RNE reference as f16.c
    uint16_t s = (x >> 16) & 0x8000; uint32_t a = x & 0x7fffffff;
    if (a > 0x7f800000) return s | 0x7e00 | ((a >> 13) & 0x3ff);
    if (a == 0x7f800000) return s | 0x7c00;
    int e; uint32_t sig;
    if (a >= 0x00800000) { e = (int)(a >> 23) - 127; sig = (a & 0x7fffff) | 0x800000; } else { e = -126; sig = a; }
    if (!sig) return s;
    int sh = (e >= -14) ? 13 : -(e + 1); uint32_t q;
    if (sh >= 32) q = 0; else { q = sig >> sh; uint32_t r = sig & ((1u << sh) - 1), h = 1u << (sh - 1); if (r > h || (r == h && (q & 1))) q++; }
    uint32_t bits = (e >= -14) ? ((uint32_t)(e + 15) << 10) + q - 0x400 : q;
    if (bits >= 0x7c00) bits = 0x7c00;
    return s | (uint16_t)bits;
}
static uint16_t ref_bf16(uint32_t u) {
    if ((u & 0x7fffffff) > 0x7f800000) return (uint16_t)((u >> 16) | 0x40);
    uint32_t q = u >> 16, r = u & 0xffff; if (r > 0x8000 || (r == 0x8000 && (q & 1))) q++; return (uint16_t)q;
}
// ---- ncnn ----
static uint16_t ncnn_f32_to_f16(uint32_t u) {
    unsigned short sign = (u & 0x80000000) >> 31, exponent = (u & 0x7F800000) >> 23;
    unsigned int significand = u & 0x7FFFFF; unsigned short fp16;
    if (exponent == 0) fp16 = (sign << 15);
    else if (exponent == 0xFF) fp16 = (sign << 15) | (0x1F << 10) | (significand ? 0x200 : 0x00);
    else {
        short newexp = exponent + (-127 + 15);
        if (newexp >= 31) fp16 = (sign << 15) | (0x1F << 10);
        else if (newexp <= 0) fp16 = (sign << 15);
        else { significand += 0x1000; fp16 = (sign << 15) | ((newexp << 10) + (significand >> 13)); }
    }
    return fp16;
}
static uint32_t ncnn_f16_to_f32(uint16_t value) {
    unsigned short sign = (value & 0x8000) >> 15, exponent = (value & 0x7c00) >> 10, significand = value & 0x03FF; uint32_t u;
    if (exponent == 0) {
        if (significand == 0) u = (uint32_t)sign << 31;
        else { exponent = 0; while ((significand & 0x200) == 0) { significand <<= 1; exponent++; }
               significand <<= 1; significand &= 0x3FF; u = ((uint32_t)sign << 31) | ((uint32_t)(-exponent + (-15 + 127)) << 23) | ((uint32_t)significand << 13); }
    } else if (exponent == 0x1F) u = ((uint32_t)sign << 31) | (0xFFu << 23) | ((uint32_t)significand << 13);
    else u = ((uint32_t)sign << 31) | ((uint32_t)(exponent + (-15 + 127)) << 23) | ((uint32_t)significand << 13);
    return u;
}
static uint16_t ncnn_f32_to_bf16(uint32_t u) { return (uint16_t)((u + 0x8000) >> 16); }
// ---- XNNPACK ----
static uint16_t xnn_f32_to_bf16(uint32_t b) {
    if ((b & 0x7F800000u) != 0x7F800000u) b += 0x7FFFu + ((b >> 16) & 1u);
    else if (b & 0x007FFFFFu) b |= 0x00400000u;
    return (uint16_t)(b >> 16);
}

int main(void) {
    long n_bad = 0, n_tie = 0, n_sub = 0, n_nan = 0, n_other = 0, nb_bad = 0, nb_tie = 0, nb_nan = 0, nb_naninf = 0, nb_nanzero = 0, nb_other = 0, x_bad = 0, x_nanpay = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:n_bad,n_tie,n_sub,n_nan,n_other,nb_bad,nb_tie,nb_nan,nb_naninf,nb_nanzero,nb_other,x_bad,x_nanpay)
    for (int64_t blk = 0; blk < NBLK; blk++)
        for (uint32_t k = 0; k < BLK; k++) {
            uint32_t u = (uint32_t)(blk << 20) | k; int isn = (u & 0x7fffffff) > 0x7f800000;
            uint16_t r = ref_f16(u), o = ncnn_f32_to_f16(u);
            if (isn) { if (!(((o & 0x7c00) == 0x7c00) && (o & 0x3ff))) n_nan++; }
            else if (o != r) {
                n_bad++;
                uint32_t a = u & 0x7fffffff; int e = (int)(a >> 23) - 127;
                if (e < -14) n_sub++; else if ((a & 0x1fff) == 0x1000) n_tie++; else n_other++;
            }
            uint16_t rb = ref_bf16(u), ob = ncnn_f32_to_bf16(u), xb = xnn_f32_to_bf16(u);
            if (isn) {
                if (!(((ob & 0x7f80) == 0x7f80) && (ob & 0x7f))) { nb_nan++; if ((ob & 0x7fff) == 0x7f80) nb_naninf++; else if ((ob & 0x7fff) == 0) nb_nanzero++; }
                if (!(((xb & 0x7f80) == 0x7f80) && (xb & 0x7f))) x_bad++;
                if (xb != rb) x_nanpay++;
            } else {
                if (ob != rb) { nb_bad++; if ((u & 0xffff) == 0x8000) nb_tie++; else nb_other++; }
                if (xb != rb) x_bad++;
            }
        }
    printf("ncnn float32_to_float16 vs RNE, all 2^32: %ld non-NaN mismatches = %ld ties rounded away + %ld fp16-subnormal results flushed to 0 + %ld other; NaN->non-NaN: %ld\n",
           n_bad, n_tie, n_sub, n_other, n_nan);
    uint32_t w1 = 0x3f801000u, w2 = 0x33800001u, w3 = 0x387fc000u;
    printf("  witnesses: %a -> ncnn 0x%04x, RNE 0x%04x; %a -> ncnn 0x%04x, RNE 0x%04x; %a (largest fp16 subnormal range) -> ncnn 0x%04x, RNE 0x%04x\n",
           f_of(w1), ncnn_f32_to_f16(w1), ref_f16(w1), f_of(w2), ncnn_f32_to_f16(w2), ref_f16(w2), f_of(w3), ncnn_f32_to_f16(w3), ref_f16(w3));
    long h_bad = 0;
    for (uint32_t h = 0; h < 65536; h++) {
        uint32_t o = ncnn_f16_to_f32((uint16_t)h); uint16_t hh = (uint16_t)h;
        int isn = ((hh & 0x7c00) == 0x7c00) && (hh & 0x3ff);
        uint32_t s = (uint32_t)(hh & 0x8000) << 16, e = (hh >> 10) & 0x1f, m = hh & 0x3ff, r;
        if (e == 31) r = s | 0x7f800000 | (m << 13);
        else if (e == 0) { if (!m) r = s; else { int kk = 0; while (!(m & 0x400)) { m <<= 1; kk++; } r = s | ((uint32_t)(113 - kk) << 23) | ((m & 0x3ff) << 13); } }
        else r = s | ((e + 112) << 23) | (m << 13);
        if (o != r && !isn) h_bad++;
    }
    printf("ncnn float16_to_float32 vs exact, all 2^16 (NaN payload kept unquieted): %ld mismatches\n", h_bad);
    printf("ncnn float32_to_bfloat16 ((u+0x8000)>>16) vs RNE: %ld non-NaN mismatches (%ld exact ties rounded up in magnitude, %ld other); NaN inputs giving a non-NaN: %ld (to +-inf %ld, to +-0 %ld)\n",
           nb_bad, nb_tie, nb_other, nb_nan, nb_naninf, nb_nanzero);
    printf("  witnesses: 0x3f808000 -> 0x%04x (RNE 0x%04x); NaN 0x7f807fff -> 0x%04x; NaN 0x7fff8000 -> 0x%04x; NaN 0xffff8000 -> 0x%04x\n",
           ncnn_f32_to_bf16(0x3f808000u), ref_bf16(0x3f808000u), ncnn_f32_to_bf16(0x7f807fffu), ncnn_f32_to_bf16(0x7fff8000u), ncnn_f32_to_bf16(0xffff8000u));
    printf("XNNPACK math_cvt_bf16_fp32 vs RNE ref (NaN must stay NaN): %ld bad; NaN bit patterns differing from (u>>16)|0x40: %ld\n", x_bad, x_nanpay);
    return 0;
}
