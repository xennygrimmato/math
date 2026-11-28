// Exhaustive check of fp32<->fp16 conversion paths in ggml (llama.cpp 115deee8).
//
// Models (our own transcriptions, not upstream code):
//   ggml_port_*   ggml/src/ggml-impl.h:415-462  ggml_compute_fp16_to_fp32 / ggml_compute_fp32_to_fp16
//                 (the portable path; also what fills ggml_table_f32_f16, ggml-cpu.c:4039-4045,
//                 and what GGML_FP32_TO_FP16 is everywhere outside ggml-cpu)
//   s390_*        ggml/src/ggml-cpu/simd-mappings.h:1247-1263 __lzs_f32cx4_to_f16 (lane model)
//   x87 variants  the portable algorithm evaluated with FLT_EVAL_METHOD==2 (32-bit x86 without SSE):
//                 'std' rounds to float at every assignment (C, -fexcess-precision=standard),
//                 'fast' keeps the sum in extended precision until it is passed to fp32_to_bits.
//   ftz           the portable algorithm with MXCSR.FTZ|DAZ set (as an application might).
// References: (1) integer-only RNE converter written here; (2) F16C hardware (vcvtps2ph imm=0,
// vcvtph2ps) on this machine; (3) numpy, via py/numpy_f16_check.py.
#include "common.h"
#include <immintrin.h>

// ---------------- integer reference ----------------
// returns binary16 bits, RNE; NaN -> sign | 0x7e00 | top 9 payload bits (x86/ARM DN=0 policy)
static uint16_t ref_f32_to_f16(uint32_t x) {
    uint16_t s = (x >> 16) & 0x8000;
    uint32_t a = x & 0x7fffffff;
    if (a > 0x7f800000) return s | 0x7e00 | ((a >> 13) & 0x3ff);
    if (a == 0x7f800000) return s | 0x7c00;
    int e; uint32_t sig;
    if (a >= 0x00800000) { e = (int)(a >> 23) - 127; sig = (a & 0x7fffff) | 0x800000; }
    else { e = -126; sig = a; }        // fp32 subnormal: value = sig * 2^(-126-23)
    if (sig == 0) return s;
    // value = sig * 2^(e-23)
    int sh;                            // number of low bits of sig to drop
    uint32_t base;                     // exponent contribution
    if (e >= -14) { sh = 13; base = (uint32_t)(e + 15) << 10; }
    else          { sh = -(e + 1); base = 0; }   // subnormal unit 2^-24: sig*2^(e+1) units
    uint32_t q;
    if (sh >= 32) q = 0;
    else {
        q = sig >> sh;
        uint32_t r = sig & ((1u << sh) - 1), half = 1u << (sh - 1);
        if (r > half || (r == half && (q & 1))) q++;
    }
    uint32_t bits = (e >= -14) ? base + q - 0x400 : q;   // carry from q propagates into the exponent
    if (bits >= 0x7c00) bits = 0x7c00;
    return s | (uint16_t)bits;
}
static uint32_t ref_f16_to_f32(uint16_t h) {
    uint32_t s = (uint32_t)(h & 0x8000) << 16, e = (h >> 10) & 0x1f, m = h & 0x3ff;
    if (e == 31) return m ? (s | 0x7fc00000 | (m << 13)) : (s | 0x7f800000);
    if (e == 0) {
        if (!m) return s;
        int k = 0; while (!(m & 0x400)) { m <<= 1; k++; }
        return s | ((uint32_t)(127 - 15 + 1 - k) << 23) | ((m & 0x3ff) << 13);
    }
    return s | ((e + 112) << 23) | (m << 13);
}

// ---------------- ggml portable path (ggml-impl.h:415-462) ----------------
static float ggml_port_f16_to_f32(uint16_t h) {
    const uint32_t w = (uint32_t)h << 16;
    const uint32_t sign = w & 0x80000000u;
    const uint32_t two_w = w + w;
    const uint32_t exp_offset = 0xE0u << 23;
    const float exp_scale = 0x1.0p-112f;
    const float normalized_value = f_of((two_w >> 4) + exp_offset) * exp_scale;
    const uint32_t magic_mask = 126u << 23;
    const float magic_bias = 0.5f;
    const float denormalized_value = f_of((two_w >> 17) | magic_mask) - magic_bias;
    const uint32_t denormalized_cutoff = 1u << 27;
    const uint32_t result = sign | (two_w < denormalized_cutoff ? u_of(denormalized_value) : u_of(normalized_value));
    return f_of(result);
}
static uint16_t ggml_port_f32_to_f16(float f) {
    const float scale_to_inf = 0x1.0p+112f, scale_to_zero = 0x1.0p-110f;
    float base = (fabsf(f) * scale_to_inf) * scale_to_zero;
    const uint32_t w = u_of(f), shl1_w = w + w, sign = w & 0x80000000u;
    uint32_t bias = shl1_w & 0xFF000000u;
    if (bias < 0x71000000u) bias = 0x71000000u;
    base = f_of((bias >> 1) + 0x07800000u) + base;
    const uint32_t bits = u_of(base);
    const uint32_t exp_bits = (bits >> 13) & 0x00007C00u, mantissa_bits = bits & 0x00000FFFu;
    const uint32_t nonsign = exp_bits + mantissa_bits;
    return (uint16_t)((sign >> 16) | (shl1_w > 0xFF000000u ? 0x7E00u : nonsign));
}
// x87 extended-precision evaluation (FLT_EVAL_METHOD == 2)
static uint16_t ggml_port_f32_to_f16_x87(float f, int fast) {
    const long double scale_to_inf = 0x1.0p+112L, scale_to_zero = 0x1.0p-110L;
    long double base_x = (fabsl((long double)f) * scale_to_inf) * scale_to_zero;   // no overflow in extended range
    const uint32_t w = u_of(f), shl1_w = w + w, sign = w & 0x80000000u;
    uint32_t bias = shl1_w & 0xFF000000u;
    if (bias < 0x71000000u) bias = 0x71000000u;
    uint32_t bits;
    if (!fast) {
        volatile float base = (float)base_x;                                     // rounded at assignment
        volatile float sum = (float)((long double)f_of((bias >> 1) + 0x07800000u) + (long double)base);
        bits = u_of(sum);
    } else {
        long double sum_x = (long double)f_of((bias >> 1) + 0x07800000u) + base_x; // kept extended
        volatile float sum = (float)sum_x;                                       // rounded once, at the call
        bits = u_of(sum);
    }
    const uint32_t nonsign = ((bits >> 13) & 0x7C00u) + (bits & 0xFFFu);
    return (uint16_t)((sign >> 16) | (shl1_w > 0xFF000000u ? 0x7E00u : nonsign));
}
// s390 vector lane model (simd-mappings.h:1247-1263); vec_max on unsigned lanes
static uint16_t s390_f32_to_f16(float f) {
    float v_base = (fabsf(f) * 0x1.0p+112f) * 0x1.0p-110f;
    uint32_t v_w = u_of(f), v_shl1_w = v_w + v_w, v_sign = v_w & 0x80000000u;
    uint32_t t = v_shl1_w & 0xFF000000u, v_bias = t > 0x71000000u ? t : 0x71000000u;
    v_base = f_of((v_bias >> 1) + 0x07800000u) + v_base;
    uint32_t v_bits = u_of(v_base);
    uint32_t v_nonsign = ((v_bits >> 13) & 0x7C00u) + (v_bits & 0xFFFu);
    uint32_t is_nan = v_shl1_w > 0xFF000000u;
    return (uint16_t)((v_sign >> 16) | (is_nan ? 0x7E00u : v_nonsign));
}

static void set_ftz_daz(int on) {
    unsigned m = _mm_getcsr();
    if (on) m |= 0x8040; else m &= ~0x8040u;
    _mm_setcsr(m);
}

enum { V_PORT, V_PORT_FTZ, V_X87STD, V_X87FAST, V_S390, V_F16C, NV };
static const char *vname[NV] = {"ggml portable", "ggml portable, FTZ+DAZ", "portable on x87 (excess precision, standard)",
                                "portable on x87 (excess precision, fast)", "s390 VXE lane model", "F16C hardware"};

int main(void) {
    // ---------- fp16 -> fp32, all 2^16 ----------
    long bad16[3] = {0}; int first16[3] = {-1, -1, -1};
    long nan_in = 0, nan_payload_kept_port = 0;
    for (int ftz = 0; ftz < 2; ftz++) {
        set_ftz_daz(ftz);
        for (uint32_t h = 0; h < 65536; h++) {
            uint32_t r = ref_f16_to_f32((uint16_t)h);
            uint32_t p = u_of(ggml_port_f16_to_f32((uint16_t)h));
            uint32_t hw = u_of(_mm_cvtss_f32(_mm_cvtph_ps(_mm_cvtsi32_si128((int)h))));
            if (p != r) { bad16[ftz]++; if (first16[ftz] < 0) first16[ftz] = (int)h; }
            if (!ftz) {
                if (hw != r) { bad16[2]++; if (first16[2] < 0) first16[2] = (int)h; }
                if (((h >> 10) & 31) == 31 && (h & 0x3ff)) { nan_in++; if (p == r) nan_payload_kept_port++; }
            }
        }
    }
    set_ftz_daz(0);
    printf("fp16->fp32 over all 65536 inputs (bitwise, NaN payload included):\n");
    printf("  ggml portable vs integer ref:            %ld mismatches (first %d)\n", bad16[0], first16[0]);
    printf("  ggml portable (FTZ+DAZ) vs integer ref:  %ld mismatches (first %d)\n", bad16[1], first16[1]);
    printf("  F16C vcvtph2ps vs integer ref:           %ld mismatches (first %d)\n", bad16[2], first16[2]);
    printf("  NaN inputs %ld; portable output = sign|quiet|payload<<13 for %ld of them\n", nan_in, nan_payload_kept_port);

    // ---------- fp32 -> fp16, all 2^32 ----------
    long bad[NV] = {0}, badnan[NV] = {0}; uint32_t first[NV]; for (int v = 0; v < NV; v++) first[v] = 0xffffffffu;
    long nnan = 0;
    #pragma omp parallel
    {
        long lbad[NV] = {0}, lbadnan[NV] = {0}, lnnan = 0; uint32_t lfirst[NV]; for (int v = 0; v < NV; v++) lfirst[v] = 0xffffffffu;
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < NBLK; blk++) {
            for (uint32_t k = 0; k < BLK; k += 8) {
                uint32_t u0 = (uint32_t)(blk << 20) | k;
                uint32_t uu[8]; for (int i = 0; i < 8; i++) uu[i] = u0 + i;
                __m256 xv; memcpy(&xv, uu, 32);
                __m128i hv = _mm256_cvtps_ph(xv, _MM_FROUND_TO_NEAREST_INT);
                uint16_t hw[8]; memcpy(hw, &hv, 16);
                for (int i = 0; i < 8; i++) {
                    uint32_t u = uu[i]; float f = f_of(u);
                    int isnan_in = (u & 0x7fffffff) > 0x7f800000;
                    uint16_t r = ref_f32_to_f16(u);
                    uint16_t out[NV];
                    out[V_PORT] = ggml_port_f32_to_f16(f);
                    out[V_PORT_FTZ] = 0; // filled below in a separate pass
                    out[V_X87STD] = ggml_port_f32_to_f16_x87(f, 0);
                    out[V_X87FAST] = ggml_port_f32_to_f16_x87(f, 1);
                    out[V_S390] = s390_f32_to_f16(f);
                    out[V_F16C] = hw[i];
                    if (isnan_in) lnnan++;
                    for (int v = 0; v < NV; v++) {
                        if (v == V_PORT_FTZ) continue;
                        if (isnan_in) {
                            // NaN: only require a NaN with the right sign; payload policy reported separately
                            int okn = ((out[v] & 0x7c00) == 0x7c00) && (out[v] & 0x3ff) && ((out[v] & 0x8000) == (r & 0x8000));
                            if (!okn) lbadnan[v]++;
                        } else if (out[v] != r) { lbad[v]++; if (u < lfirst[v]) lfirst[v] = u; }
                    }
                }
            }
        }
        #pragma omp critical
        {
            for (int v = 0; v < NV; v++) { bad[v] += lbad[v]; badnan[v] += lbadnan[v]; if (lfirst[v] < first[v]) first[v] = lfirst[v]; }
            nnan += lnnan;
        }
    }
    // FTZ+DAZ pass (MXCSR is per thread)
    #pragma omp parallel
    {
        set_ftz_daz(1);
        long lb = 0, lbn = 0; uint32_t lf = 0xffffffffu;
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < NBLK; blk++)
            for (uint32_t k = 0; k < BLK; k++) {
                uint32_t u = (uint32_t)(blk << 20) | k;
                uint16_t r = ref_f32_to_f16(u), o = ggml_port_f32_to_f16(f_of(u));
                if ((u & 0x7fffffff) > 0x7f800000) { if (!(((o & 0x7c00) == 0x7c00) && (o & 0x3ff))) lbn++; }
                else if (o != r) { lb++; if (u < lf) lf = u; }
            }
        set_ftz_daz(0);
        #pragma omp critical
        { bad[V_PORT_FTZ] += lb; badnan[V_PORT_FTZ] += lbn; if (lf < first[V_PORT_FTZ]) first[V_PORT_FTZ] = lf; }
    }
    printf("\nfp32->fp16 over all 2^32 inputs (non-NaN bitwise vs integer RNE reference; %ld NaN inputs checked for NaN-with-sign only):\n", nnan);
    for (int v = 0; v < NV; v++) {
        printf("  %-46s non-NaN mismatches %11ld", vname[v], bad[v]);
        if (bad[v]) printf(" (first 0x%08x = %a -> ref 0x%04x)", first[v], f_of(first[v]), ref_f32_to_f16(first[v]));
        printf("; NaN not-NaN-or-sign-wrong %ld\n", badnan[v]);
    }
    // ---------- detail for the x87 variants: which inputs fail ----------
    for (int fast = 0; fast < 2; fast++) {
        long novf = 0, nother = 0; uint32_t lo_ovf = 0xffffffffu, hi_ovf = 0, ex_other = 0;
        for (uint32_t a = 0; a < 0x7f800000u; a++) {   // positive finite only (sign symmetric)
            uint16_t r = ref_f32_to_f16(a), o = ggml_port_f32_to_f16_x87(f_of(a), fast);
            if (o == r) continue;
            if (r == 0x7c00) { novf++; if (a < lo_ovf) lo_ovf = a; if (a > hi_ovf) hi_ovf = a; }
            else { nother++; if (!ex_other) ex_other = a; }
        }
        printf("\nx87 %s: positive finite inputs that should overflow to inf but do not: %ld (from %a to %a)\n",
               fast ? "fast" : "std", novf, f_of(lo_ovf), f_of(hi_ovf));
        printf("  other mismatches (non-overflow): %ld%s", nother, nother ? "" : "\n");
        if (nother) printf(" e.g. 0x%08x = %a: ref 0x%04x got 0x%04x\n", ex_other, f_of(ex_other), ref_f32_to_f16(ex_other), ggml_port_f32_to_f16_x87(f_of(ex_other), fast));
        float ex[] = {65504.f, 65519.99f, 65520.f, 65536.f, 1e5f, 3.0e38f};
        for (int i = 0; i < 6; i++) printf("  x87 %s f=%-12g -> 0x%04x (ref 0x%04x, plain portable 0x%04x)\n", fast ? "fast" : "std ",
                                           ex[i], ggml_port_f32_to_f16_x87(ex[i], fast), ref_f32_to_f16(u_of(ex[i])), ggml_port_f32_to_f16(ex[i]));
    }
    // ---------- NaN payload policy ----------
    uint32_t nans[] = {0x7f800001u, 0x7fc00000u, 0xffc00001u, 0x7f802000u, 0x7fbfffffu, 0xffffffffu};
    printf("\nNaN fp32->fp16 (input: portable / s390 model / F16C / int-ref(x86 policy))\n");
    for (int i = 0; i < 6; i++) {
        __m128i h = _mm_cvtps_ph(_mm_set_ss(f_of(nans[i])), 0);
        printf("  0x%08x: 0x%04x 0x%04x 0x%04x 0x%04x\n", nans[i], ggml_port_f32_to_f16(f_of(nans[i])), s390_f32_to_f16(f_of(nans[i])),
               (uint16_t)_mm_extract_epi16(h, 0), ref_f32_to_f16(nans[i]));
    }
    uint16_t hn[] = {0x7c01, 0x7e00, 0xfe01, 0x7dff, 0xffff};
    printf("NaN fp16->fp32 (input: portable(x86 mulss) / F16C)\n");
    for (int i = 0; i < 5; i++)
        printf("  0x%04x: 0x%08x 0x%08x\n", hn[i], u_of(ggml_port_f16_to_f32(hn[i])), u_of(_mm_cvtss_f32(_mm_cvtph_ps(_mm_cvtsi32_si128(hn[i])))));
    return 0;
}

// exported for py/numpy_f16_check.py (built as a shared object by run.sh)
void ref_f32_to_f16_chunk(uint32_t start, uint32_t n, uint16_t *out) { for (uint32_t i = 0; i < n; i++) out[i] = ref_f32_to_f16(start + i); }
void port_f32_to_f16_chunk(uint32_t start, uint32_t n, uint16_t *out) { for (uint32_t i = 0; i < n; i++) out[i] = ggml_port_f32_to_f16(f_of(start + i)); }
