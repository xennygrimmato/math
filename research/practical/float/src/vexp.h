// Scalar lane models of the vectorised expf variants in ggml (llama.cpp 115deee8,
// ggml/src/ggml-cpu/vec.h).  One function per architecture, each transcribed from its own source
// lines with the documented semantics of every instruction (fused ops -> fmaf, unfused -> two
// roundings).  The file must be compiled with -ffp-contract=off so that the compiler adds no FMA.
#pragma once
#include "common.h"

#define EXP_R   0x1.8p23f
#define EXP_L   0x1.715476p+0f
#define EXP_C1  0x1.62e4p-1f
#define EXP_C2  0x1.7f7d1cp-20f
#define EXP_P1  0x1.ffffecp-1f
#define EXP_P2  0x1.fffdb6p-2f
#define EXP_P3  0x1.555e66p-3f
#define EXP_P4  0x1.573e2ep-5f
#define EXP_P5  0x1.0e4020p-7f

// NEON (aarch64), vec.h:1184-1205
static inline float vexp_neon(float x) {
    const float r = EXP_R;
    const float z = fmaf(x, EXP_L, r);                       // vfmaq_f32(r, x, L)
    const float n = z - r;
    const float b = fmaf(-n, EXP_C2, fmaf(-n, EXP_C1, x));    // vfmsq(vfmsq(x, n, C1), n, C2)
    const uint32_t e = u_of(z) << 23;
    const float k = f_of(e + u_of(1.0f));
    const int c = fabsf(n) > 126.0f;                         // vcagtq
    const float u = b * b;
    const float j = fmaf(fmaf(fmaf(EXP_P5, b, EXP_P4), u, fmaf(EXP_P3, b, EXP_P2)), u, EXP_P1 * b);
    if (!c) return fmaf(j, k, k);                            // vfmaq_f32(k, j, k) (lane result identical with/without early exit)
    const uint32_t d = (n <= 0.0f) ? 0x82000000u : 0u;       // vclezq & 0x82000000
    const float s1 = f_of(d + 0x7f000000u), s2 = f_of(e - d);
    return fabsf(n) > 192.0f ? s1 * s1 : (c ? fmaf(s2, j, s2) * s1 : fmaf(k, j, k));
}
// SVE, vec.h:1141-1159 (no early exit; svsel)
static inline float vexp_sve(float x) {
    const float r = EXP_R;
    const float z = fmaf(x, EXP_L, r);                       // svmla_n(r, x, L)
    const float n = z - r;
    const float b = fmaf(-n, EXP_C2, fmaf(-n, EXP_C1, x));    // svmls_n(svmls_n(x, n, C1), n, C2)
    const uint32_t e = u_of(z) << 23;
    const float k = f_of(e + u_of(1.0f));
    const int c = fabsf(n) > 126.0f;                         // svacgt_n
    const float u = b * b;
    const float j = fmaf(fmaf(fmaf(EXP_P5, b, EXP_P4), u, fmaf(EXP_P3, b, EXP_P2)), u, b * EXP_P1);
    const uint32_t d = (n <= 0.0f) ? 0x82000000u : 0u;       // svdup_n_u32_z(svcmple(n,0), 0x82000000)
    const float s1 = f_of(d + 0x7f000000u), s2 = f_of(e - d);
    return fabsf(n) > 192.0f ? s1 * s1 : (c ? fmaf(s2, j, s2) * s1 : fmaf(k, j, k));
}
// AVX2+FMA, vec.h:1280-1318 (also SSE2 with __FMA__, vec.h:1350-1379, same operation order)
static inline float vexp_avx2(float x) {
    const float r = EXP_R;
    const float z = fmaf(x, EXP_L, r);                       // _mm256_fmadd_ps(x, L, r)
    const float n = z - r;
    const float b = fmaf(-n, EXP_C2, fmaf(-n, EXP_C1, x));    // fnmadd(n, C2, fnmadd(n, C1, x))
    const uint32_t e = u_of(z) << 23;
    const float k = f_of(e + u_of(1.0f));
    const int c = fabsf(n) > 126.0f;                         // cmp(andnot(-0,n), 126, GT_OQ)
    const float u = b * b;
    const float j = fmaf(fmaf(fmaf(EXP_P5, b, EXP_P4), u, fmaf(EXP_P3, b, EXP_P2)), u, EXP_P1 * b);
    if (!c) return fmaf(j, k, k);
    const uint32_t g = (n <= 0.0f) ? 0x82000000u : 0u;
    const float s1 = f_of(g + 0x7f000000u), s2 = f_of(e - g);
    const int dd = fabsf(n) > 192.0f;
    return dd ? s1 * s1 : (c ? fmaf(s2, j, s2) * s1 : fmaf(k, j, k));
}
// s390x VXE, vec.h:1403-1426: vec_madd(a,b,c)=a*b+c fused, vec_nmsub(a,b,c)=c-a*b fused
static inline float vexp_vxe(float x) {
    const float v_r = EXP_R;
    const float v_z = fmaf(x, EXP_L, v_r);
    const float v_n = v_z - v_r;
    const float v_b = fmaf(-v_n, EXP_C2, fmaf(-v_n, EXP_C1, x));
    const uint32_t v_e = u_of(v_z) << 23;
    const float v_k = f_of(v_e + u_of(1.0f));
    const int v_c = fabsf(v_n) > 126.0f;
    const float v_u = v_b * v_b;
    const float v_j = fmaf(fmaf(fmaf(EXP_P5, v_b, EXP_P4), v_u, fmaf(EXP_P3, v_b, EXP_P2)), v_u, EXP_P1 * v_b);
    if (!v_c) return fmaf(v_j, v_k, v_k);
    const uint32_t v_d = (v_n <= 0.0f) ? 0x82000000u : 0u;
    const float v_s1 = f_of(v_d + 0x7f000000u), v_s2 = f_of(v_e - v_d);
    return fabsf(v_n) > 192.0f ? v_s1 * v_s1 : (v_c ? fmaf(v_s2, v_j, v_s2) * v_s1 : fmaf(v_k, v_j, v_k));
}
// RVV, vec.h:1450-1486: vfmacc(vd, a, b) = vd + a*b fused; vfnmsac(vd, a, b) = vd - a*b fused
static inline float vexp_rvv(float x) {
    const float r = EXP_R;
    const float z = fmaf(EXP_L, x, r);
    const float n = z - r;
    const float b = fmaf(-EXP_C2, n, fmaf(-EXP_C1, n, x));
    const uint32_t e = u_of(z) << 23;
    const float k = f_of(e + 0x3f800000u);
    const int c = fabsf(n) > 126.0f;
    const float u = b * b;
    const float j = fmaf(fmaf(fmaf(EXP_P5, b, EXP_P4), u, fmaf(EXP_P3, b, EXP_P2)), u, b * EXP_P1);
    if (!c) return fmaf(k, j, k);                            // vfmacc_vv(k, j, k)
    const uint32_t d = (n <= 0.0f) ? 0x82000000u : 0u;
    const float s1 = f_of(d + 0x7f000000u), s2 = f_of(e - d);
    const float r1 = c ? fmaf(s2, j, s2) * s1 : fmaf(k, j, k);
    return fabsf(n) > 192.0f ? s1 * s1 : r1;
}
// SSE2 without FMA, vec.h:1340-1379 with MADD128(x,y,z)=x*y+z and NMADD128(x,y,z)=z-x*y unfused
static inline float vexp_sse2_nofma(float x) {
    const float r = EXP_R;
    const float z = x * EXP_L + r;
    const float n = z - r;
    const float t = x - n * EXP_C1;
    const float b = t - n * EXP_C2;
    const uint32_t e = u_of(z) << 23;
    const float k = f_of(e + u_of(1.0f));
    const int c = fabsf(n) > 126.0f;
    const float u = b * b;
    const float pa = EXP_P5 * b + EXP_P4, pb = EXP_P3 * b + EXP_P2;
    const float p = pa * u + pb;
    const float j = p * u + EXP_P1 * b;
    if (!c) return j * k + k;
    const uint32_t g = (n <= 0.0f) ? 0x82000000u : 0u;
    const float s1 = f_of(g + 0x7f000000u), s2 = f_of(e - g);
    return fabsf(n) > 192.0f ? s1 * s1 : (c ? (s2 * j + s2) * s1 : k * j + k);
}
// VSCALEFPS semantics (Intel SDM), for the cases reachable here
static inline float scalef(float a, float bexp) {
    if (isnan(a)) return a + 0.0f;
    if (isnan(bexp)) return bexp + 0.0f;
    if (isinf(bexp)) {
        if (bexp > 0) return (a == 0.0f) ? NAN : copysignf(INFINITY, a);
        return isinf(a) ? NAN : copysignf(0.0f, a);
    }
    double fl = floor((double)bexp);
    if (fl > 400) fl = 400; if (fl < -400) fl = -400;
    return (float)ldexp((double)a, (int)fl);               // exact in double, one rounding to float
}
// AVX-512F+DQ, vec.h:1230-1256
static inline float vexp_avx512(float x) {
    const float r = EXP_R;
    const float z = fmaf(x, EXP_L, r);
    const float n = z - r;
    const float b = fmaf(-n, EXP_C2, fmaf(-n, EXP_C1, x));
    const int d = fabsf(n) > 192.0f;
    const float u = b * b;
    const float j = fmaf(fmaf(fmaf(EXP_P5, b, EXP_P4), u, fmaf(EXP_P3, b, EXP_P2)), u, fmaf(EXP_P1, b, 1.0f));
    const float res = scalef(j, n);
    if (!d) return res;
    const float alt = (n <= 0.0f) ? 0.0f : INFINITY;          // mask_blend(n<=0, INFINITY, 0)
    return alt;
}
// SVE FEXPA variant exp_ps_sve, vec.h:1106-1135 (used only by the Mamba-1 SSM scan, ops.cpp:10331)
static uint32_t fexpa_coeff[64];
static inline void fexpa_init(void) {
    // Arm ARM FEXPA table: nearest 23-bit fraction of 2^(i/64); checked equal to the table in the
    // Arm pseudocode (as reproduced in QEMU target/arm/tcg/sve_helper.c) by py/check_fexpa_table.py
    for (int i = 0; i < 64; i++) fexpa_coeff[i] = (uint32_t)llround((exp2(i / 64.0) - 1.0) * 8388608.0);
}
static inline int32_t cvt_s32_sat(float f) {                // FCVTZS: truncate, saturate, NaN -> 0
    if (isnan(f)) return 0;
    if (f >= 2147483648.0f) return INT32_MAX;
    if (f < -2147483648.0f) return INT32_MIN;
    return (int32_t)f;
}
static inline float fscale(float a, int32_t k) {           // FSCALE: a * 2^k, one rounding
    if (isnan(a)) return a + 0.0f;
    if (isinf(a) || a == 0.0f) return a;
    if (k > 400) k = 400; if (k < -400) k = -400;
    return (float)ldexp((double)a, k);
}
static inline float vexp_sve_fexpa(float src) {
    const float log2_e = 1.4426950409f, ln2 = 0.6931473921f, half_ln2_sq = 0.2413862043f;
    float t0 = src * log2_e;
    float t1 = floorf(t0);                                  // svrintm
    int32_t t2 = cvt_s32_sat(t1);                           // svcvt_s32_f32
    t1 = t0 - t1;
    t1 = t1 + 1.0f;
    uint32_t t3 = u_of(t1) >> 17;
    float t4 = f_of(fexpa_coeff[t3 & 63] | (((t3 >> 6) & 0xff) << 23));   // svexpa
    t4 = fscale(t4, t2);                                    // svscale
    float t5 = f_of(u_of(t1) & ~((1u << 17) - 1));
    t5 = t1 - t5;
    t0 = fmaf(t5, half_ln2_sq, ln2);                        // svmla(ln2, t5, half_ln2_sq)
    t0 = fmaf(t5, t0, 1.0f);                                // svmla(one, t5, t0)
    return t0 * t4;
}
