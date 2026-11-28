// Exhaustive check (all 2^32 float bit patterns) of ncnn's x86 float->int8 quantiser, written from
// Tencent/ncnn e8a00891 src/layer/x86/x86_usability.h:
//   scalar   float2int8 (line 190):        (int)round(v), clamp [-127,127]
//   sse      float2int8_sse (lines 334-357): v + copysign(0.5, v), cvttps2dq, packs_epi32, min 127, max -127, packs_epi16
//   avx512   float2int8_avx512 (2067-2080): same add, cvttps2dq, cvtsepi32_epi8, max -127   (modelled in C)
// against the ARM semantics (arm_usability.h 31-53, aarch64): vcvtaq_s32_f32 (round half away, saturating,
// NaN -> 0), vqmovn, max -127.  Our own code; compile: gcc -O2 -msse4.1 ncnn_float2int8_x86.c
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <smmintrin.h>

static int8_t sse_q(float v) {
    __m128 x = _mm_set1_ps(v);
    __m128 sign = _mm_and_ps(x, _mm_castsi128_ps(_mm_set1_epi32(1 << 31)));
    __m128 adj = _mm_add_ps(x, _mm_or_ps(_mm_set1_ps(0.5f), sign));
    __m128i i = _mm_cvttps_epi32(adj);
    __m128i s16 = _mm_packs_epi32(i, i);
    s16 = _mm_min_epi16(s16, _mm_set1_epi16(127));
    s16 = _mm_max_epi16(s16, _mm_set1_epi16(-127));
    __m128i s8 = _mm_packs_epi16(s16, s16);
    return (int8_t)_mm_cvtsi128_si32(s8);
}
static int8_t scalar_x86(float v) {           // (int)round(v): cvttsd2si gives INT_MIN for out-of-range / NaN
    double r = round((double)v);
    int i = _mm_cvttsd_si32(_mm_set_sd(r));
    if (i > 127) return 127; if (i < -127) return -127; return (int8_t)i;
}
static int8_t arm_q(float v) {               // vcvtaq_s32_f32: round half away from zero, saturate, NaN -> 0
    if (isnan(v)) return 0;
    double r = round((double)v);
    if (r > 127) return 127; if (r < -127) return -127; return (int8_t)r;
}
int main(void) {
    uint64_t d_sse_scalar = 0, d_sse_arm = 0, d_scalar_arm = 0, d_finite_small = 0;
    uint32_t ex_ss = 0, ex_sa = 0, ex_fs = 0; int got_ss = 0, got_sa = 0, got_fs = 0;
    for (uint64_t u = 0; u < (1ull << 32); u++) {
        uint32_t b = (uint32_t)u; float v; memcpy(&v, &b, 4);
        int8_t a = sse_q(v), s = scalar_x86(v), m = arm_q(v);
        if (a != s) { d_sse_scalar++; if (!got_ss) { ex_ss = b; got_ss = 1; } }
        if (a != m) { d_sse_arm++; if (!got_sa) { ex_sa = b; got_sa = 1; } }
        if (s != m) d_scalar_arm++;
        if (a != m && !isnan(v) && fabsf(v) < 2147483648.f) { d_finite_small++; if (!got_fs) { ex_fs = b; got_fs = 1; } }
    }
    float f;
    printf("sse vs x86 scalar: %llu differ", (unsigned long long)d_sse_scalar);
    if (got_ss) { memcpy(&f, &ex_ss, 4); printf(" (first 0x%08x = %.9g: sse %d scalar %d)", ex_ss, f, sse_q(f), scalar_x86(f)); }
    printf("\nsse vs arm: %llu differ; of which finite with |v| < 2^31: %llu", (unsigned long long)d_sse_arm, (unsigned long long)d_finite_small);
    if (got_fs) { memcpy(&f, &ex_fs, 4); printf(" (first 0x%08x = %.9g: sse %d arm %d)", ex_fs, f, sse_q(f), arm_q(f)); }
    printf("\nx86 scalar vs arm: %llu differ\n", (unsigned long long)d_scalar_arm);
    float probes[] = {0.49999997f, -0.49999997f, 0.5f, 1.5f, 2147483520.f, 2147483648.f, 3e9f, INFINITY, -INFINITY, NAN, -3e9f, 1e30f};
    for (unsigned k = 0; k < sizeof probes / sizeof *probes; k++)
        printf("  v=%-14.9g sse %4d  x86-scalar %4d  arm %4d\n", probes[k], sse_q(probes[k]), scalar_x86(probes[k]), arm_q(probes[k]));
    return 0;
}
