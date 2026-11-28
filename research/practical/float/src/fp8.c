// fp32 -> FP8 E4M3 (OCP, saturating) and fp32 -> UE4M3 scale encoders of ggml (llama.cpp 115deee8,
// ggml/src/ggml-impl.h:557-587 ggml_fp32_to_ue4m3, 610-640 ggml_fp32_to_f8_e4m3, decoders 539-608),
// exhaustive over all 2^32 inputs against a nearest-value search with ties to the even code.
#include "common.h"

static float dec_e4m3(uint8_t x) {            // ggml_f8_e4m3_to_fp32 (OCP: 0x7f/0xff NaN)
    uint8_t ax = x & 0x7f; if (ax == 0x7f) return NAN;
    uint32_t e = (ax >> 3) & 0xf, m = ax & 7;
    float v = e == 0 ? (float)m * (1.0f / 512.0f) : f_of(((e + 120) << 23) | (m << 20));
    return f_of(u_of(v) | ((uint32_t)(x & 0x80) << 24));
}
static int ggml_rne(float x) { const int value = (int)floorf(x); const float fr = x - value; return fr > 0.5f || (fr == 0.5f && (value & 1)) ? value + 1 : value; }
static uint8_t ggml_enc_e4m3(float x) {      // transcription of ggml_fp32_to_f8_e4m3
    const uint8_t sign = signbit(x) ? 0x80 : 0; x = fabsf(x);
    if (isnan(x)) return 0x7F;
    if (x == 0.0f) return sign;
    if (isinf(x) || x >= 448.0f) return sign | 0x7E;
    if (x < 0.015625f) return sign | (uint8_t)ggml_rne(x * 512.0f);
    int exp; const float mant = frexpf(x, &exp) * 2.0f;
    int ee = exp + 6, em = ggml_rne((mant - 1.0f) * 8.0f);
    if (em == 8) { em = 0; ee++; }
    if (ee > 15 || (ee == 15 && em > 6)) return sign | 0x7E;
    return sign | (uint8_t)(ee << 3) | (uint8_t)em;
}
static float dec_ue4m3_raw(uint8_t x) {       // value of code x (unsigned E4M3) without ggml's *0.5
    int e = (x >> 3) & 0xF, m = x & 7; return e == 0 ? ldexpf((float)m, -9) : ldexpf(1.0f + m / 8.0f, e - 7);
}
static uint8_t ggml_enc_ue4m3(float x) {     // transcription of ggml_fp32_to_ue4m3
    if (!(x > 0.0f)) return 0;
    if (x > 448.0f) x = 448.0f;
    uint32_t bits; memcpy(&bits, &x, 4);
    int fe = ((bits >> 23) & 0xFF) - 127, fm = (bits >> 20) & 0x7, ue = fe + 7;
    if (ue <= 0) { int man = (int)(x * 512.0f + 0.5f); if (man > 7) man = 7; if (man < 1) return 0; return (uint8_t)man; }
    if (ue >= 15) return 0x7E;
    int rb = (bits >> 19) & 1, um = fm + rb;
    if (um > 7) { um = 0; ue++; if (ue >= 15) return 0x7E; }
    return (uint8_t)((ue << 3) | um);
}
static float vals[127];
static uint8_t nearest(float a, int maxcode) {   // a >= 0 finite; codes 0..maxcode, ties to even code; saturating
    if (a >= vals[maxcode]) return (uint8_t)maxcode;
    int lo = 0, hi = maxcode;                       // vals increasing
    while (hi - lo > 1) { int mid = (lo + hi) / 2; if (vals[mid] <= a) lo = mid; else hi = mid; }
    double dl = (double)a - vals[lo], dh = (double)vals[hi] - a;
    if (dl < dh) return (uint8_t)lo; if (dh < dl) return (uint8_t)hi;
    return (uint8_t)((lo & 1) ? hi : lo);
}
int main(void) {
    for (int c = 0; c < 127; c++) vals[c] = dec_e4m3((uint8_t)c);
    long bad = 0, bad_ue = 0, ue_tie = 0, ue_sub = 0, ue_top = 0, ue_other = 0; uint32_t w = 0, wu = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:bad,bad_ue,ue_tie,ue_sub,ue_top,ue_other)
    for (int64_t blk = 0; blk < NBLK; blk++)
        for (uint32_t k = 0; k < BLK; k++) {
            uint32_t u = (uint32_t)(blk << 20) | k; float x = f_of(u);
            uint8_t r;
            if (isnan(x)) r = 0x7F; else { r = isinf(x) ? 0x7E : nearest(fabsf(x), 0x7E); r |= (u >> 31) << 7; }
            if (ggml_enc_e4m3(x) != r) { bad++; w = u; }
            if (x > 0.0f && !isnan(x)) {             // UE4M3: positive only, max code 0x7E (448), as ggml saturates
                uint8_t ru = isinf(x) ? 0x7E : nearest(x, 0x7E), g = ggml_enc_ue4m3(x);
                if (g != ru) {
                    bad_ue++; wu = u;
                    float lo = dec_ue4m3_raw(ru < g ? ru : g), hi = dec_ue4m3_raw(ru < g ? g : ru);
                    if (x < 0.015625f) ue_sub++; else if (x >= 240.0f) ue_top++; else if (fabs(x - (lo + hi) / 2) == 0) ue_tie++; else ue_other++;
                }
            }
        }
    printf("ggml_fp32_to_f8_e4m3 vs nearest-even saturating reference, all 2^32: %ld mismatches%s", bad, bad ? "" : "\n");
    if (bad) printf(" (e.g. 0x%08x)\n", w);
    printf("ggml_fp32_to_ue4m3 vs nearest-even saturating reference, all positive non-NaN: %ld mismatches"
           " (ties not to even %ld, subnormal range %ld, top binade/saturation %ld, other %ld); e.g. 0x%08x=%a -> ggml 0x%02x, ref 0x%02x\n",
           bad_ue, ue_tie, ue_sub, ue_top, ue_other, wu, f_of(wu), ggml_enc_ue4m3(f_of(wu)), nearest(f_of(wu), 0x7E));
    printf("  (the source carries a TODO for exactly these deviations: ggml-impl.h ggml_fp32_to_ue4m3)\n");
    return 0;
}
