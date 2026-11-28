// Exhaustive accuracy and cross-architecture agreement of ggml_v_expf models over all 2^32 inputs.
// Reference: glibc exp() in double (error < 1 double ulp, i.e. < 2^-28 binary32 ulp).
#include "vexp.h"
#include <immintrin.h>

// ---- our own intrinsics transcriptions (independent reference for the two x86 models) ----
__attribute__((target("avx2,fma"))) static void vexp_avx2_intr(const float *x, float *y) {
    __m256 xv = _mm256_loadu_ps(x);
    const __m256 r = _mm256_set1_ps(0x1.8p23f);
    const __m256 z = _mm256_fmadd_ps(xv, _mm256_set1_ps(0x1.715476p+0f), r);
    const __m256 n = _mm256_sub_ps(z, r);
    const __m256 b = _mm256_fnmadd_ps(n, _mm256_set1_ps(0x1.7f7d1cp-20f), _mm256_fnmadd_ps(n, _mm256_set1_ps(0x1.62e4p-1f), xv));
    const __m256i e = _mm256_slli_epi32(_mm256_castps_si256(z), 23);
    const __m256 k = _mm256_castsi256_ps(_mm256_add_epi32(e, _mm256_castps_si256(_mm256_set1_ps(1))));
    const __m256i c = _mm256_castps_si256(_mm256_cmp_ps(_mm256_andnot_ps(_mm256_set1_ps(-0.f), n), _mm256_set1_ps(126), _CMP_GT_OQ));
    const __m256 u = _mm256_mul_ps(b, b);
    const __m256 j = _mm256_fmadd_ps(_mm256_fmadd_ps(_mm256_fmadd_ps(_mm256_set1_ps(0x1.0e4020p-7f), b, _mm256_set1_ps(0x1.573e2ep-5f)), u,
                                                     _mm256_fmadd_ps(_mm256_set1_ps(0x1.555e66p-3f), b, _mm256_set1_ps(0x1.fffdb6p-2f))),
                                     u, _mm256_mul_ps(_mm256_set1_ps(0x1.ffffecp-1f), b));
    if (!_mm256_movemask_ps(_mm256_castsi256_ps(c))) { _mm256_storeu_ps(y, _mm256_fmadd_ps(j, k, k)); return; }
    const __m256i g = _mm256_and_si256(_mm256_castps_si256(_mm256_cmp_ps(n, _mm256_setzero_ps(), _CMP_LE_OQ)), _mm256_set1_epi32(0x82000000u));
    const __m256 s1 = _mm256_castsi256_ps(_mm256_add_epi32(g, _mm256_set1_epi32(0x7f000000u)));
    const __m256 s2 = _mm256_castsi256_ps(_mm256_sub_epi32(e, g));
    const __m256i d = _mm256_castps_si256(_mm256_cmp_ps(_mm256_andnot_ps(_mm256_set1_ps(-0.f), n), _mm256_set1_ps(192), _CMP_GT_OQ));
    _mm256_storeu_ps(y, _mm256_or_ps(_mm256_and_ps(_mm256_castsi256_ps(d), _mm256_mul_ps(s1, s1)),
        _mm256_andnot_ps(_mm256_castsi256_ps(d), _mm256_or_ps(_mm256_and_ps(_mm256_castsi256_ps(c), _mm256_mul_ps(_mm256_fmadd_ps(s2, j, s2), s1)),
                                                              _mm256_andnot_ps(_mm256_castsi256_ps(c), _mm256_fmadd_ps(k, j, k))))));
}
__attribute__((target("avx512f,avx512dq"))) static void vexp_avx512_intr(const float *x, float *y) {
    __m512 xv = _mm512_loadu_ps(x);
    const __m512 r = _mm512_set1_ps(0x1.8p23f);
    const __m512 z = _mm512_fmadd_ps(xv, _mm512_set1_ps(0x1.715476p+0f), r);
    const __m512 n = _mm512_sub_ps(z, r);
    const __m512 b = _mm512_fnmadd_ps(n, _mm512_set1_ps(0x1.7f7d1cp-20f), _mm512_fnmadd_ps(n, _mm512_set1_ps(0x1.62e4p-1f), xv));
    const __mmask16 d = _mm512_cmp_ps_mask(_mm512_abs_ps(n), _mm512_set1_ps(192), _CMP_GT_OQ);
    const __m512 u = _mm512_mul_ps(b, b);
    const __m512 j = _mm512_fmadd_ps(_mm512_fmadd_ps(_mm512_fmadd_ps(_mm512_set1_ps(0x1.0e4020p-7f), b, _mm512_set1_ps(0x1.573e2ep-5f)), u,
                                                     _mm512_fmadd_ps(_mm512_set1_ps(0x1.555e66p-3f), b, _mm512_set1_ps(0x1.fffdb6p-2f))),
                                     u, _mm512_fmadd_ps(_mm512_set1_ps(0x1.ffffecp-1f), b, _mm512_set1_ps(1.0F)));
    const __m512 res = _mm512_scalef_ps(j, n);
    if (_mm512_kortestz(d, d)) { _mm512_storeu_ps(y, res); return; }
    const __m512 alt = _mm512_mask_blend_ps(_mm512_cmp_ps_mask(n, _mm512_setzero_ps(), _CMP_LE_OQ), _mm512_set1_ps(INFINITY), _mm512_setzero_ps());
    _mm512_storeu_ps(y, _mm512_mask_blend_ps(d, res, alt));
}

typedef float (*fn_t)(float);
static float glibc_expf(float x) { return expf(x); }
enum { NEON, SVE, AVX2, VXE, RVV, SSE2NF, AVX512, FEXPA, LIBM, NV };
static const char *nm[NV] = {"NEON", "SVE", "AVX2/SSE2+FMA", "s390 VXE", "RVV", "SSE2 no FMA", "AVX-512 (scalef)", "SVE exp_ps_sve (FEXPA)", "glibc expf (scalar tails)"};
static fn_t fns[NV] = {vexp_neon, vexp_sve, vexp_avx2, vexp_vxe, vexp_rvv, vexp_sse2_nofma, vexp_avx512, vexp_sve_fexpa, glibc_expf};

static inline int same(float a, float b) { return (isnan(a) && isnan(b)) || u_of(a) == u_of(b); }

int main(void) {
    fexpa_init();
    maxrec mx_norm[NV], mx_sub[NV]; long notcr[NV] = {0}, ovf_bad[NV] = {0}, zero_bad[NV] = {0};
    uint32_t first_inf[NV], last_zero[NV]; long pair[NV][NV]; long intr_bad[2] = {0};
    memset(mx_norm, 0, sizeof mx_norm); memset(mx_sub, 0, sizeof mx_sub); memset(pair, 0, sizeof pair);
    for (int v = 0; v < NV; v++) { first_inf[v] = 0x7f800000u; last_zero[v] = 0x80000000u; }
    #pragma omp parallel
    {
        maxrec ln[NV], ls[NV]; long lnc[NV] = {0}, lov[NV] = {0}, lz[NV] = {0}, lp[NV][NV], lib[2] = {0};
        uint32_t lfi[NV], llz[NV];
        memset(ln, 0, sizeof ln); memset(ls, 0, sizeof ls); memset(lp, 0, sizeof lp);
        for (int v = 0; v < NV; v++) { lfi[v] = 0x7f800000u; llz[v] = 0x80000000u; }
        float xs[16], ya[16], yb[16];
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < NBLK; blk++)
            for (uint32_t kk = 0; kk < BLK; kk += 16) {
                for (int i = 0; i < 16; i++) xs[i] = f_of(((uint32_t)blk << 20 | kk) + i);
                vexp_avx2_intr(xs, ya); vexp_avx2_intr(xs + 8, ya + 8); vexp_avx512_intr(xs, yb);
                for (int i = 0; i < 16; i++) {
                    float x = xs[i]; uint32_t u = u_of(x);
                    float y[NV]; for (int v = 0; v < NV; v++) y[v] = fns[v](x);
                    if (!same(ya[i], y[AVX2])) lib[0]++;
                    if (!same(yb[i], y[AVX512])) lib[1]++;
                    double ref = exp((double)x); float cr = cr32(ref);
                    for (int v = 0; v < NV; v++) {
                        for (int w = v + 1; w < NV; w++) if (!same(y[v], y[w])) lp[v][w]++;
                        if (isnan(x)) continue;
                        if (!same(y[v], cr)) lnc[v]++;
                        if (isinf(y[v]) != isinf(cr)) lov[v]++;
                        if ((y[v] == 0.0f) != (cr == 0.0f)) lz[v]++;
                        if (isinf(y[v]) && x > 0 && u < lfi[v]) lfi[v] = u;
                        if (y[v] == 0.0f && x < 0 && u < llz[v] + 0 && 0) {}
                        if (y[v] == 0.0f && x < 0) { if (llz[v] == 0x80000000u || u < llz[v]) llz[v] = u; } // smallest |x| (x<0) giving 0
                        if (isinf(ref) || isinf(y[v])) continue;
                        double e = ulp_err(y[v], ref);
                        if (ref >= 0x1p-126) maxrec_upd(&ln[v], e, u, y[v], ref);
                        else maxrec_upd(&ls[v], e, u, y[v], ref);
                    }
                }
            }
        #pragma omp critical
        {
            for (int v = 0; v < NV; v++) {
                maxrec_merge(&mx_norm[v], &ln[v]); maxrec_merge(&mx_sub[v], &ls[v]);
                notcr[v] += lnc[v]; ovf_bad[v] += lov[v]; zero_bad[v] += lz[v];
                if (lfi[v] < first_inf[v]) first_inf[v] = lfi[v];
                if (llz[v] != 0x80000000u && (last_zero[v] == 0x80000000u || llz[v] < last_zero[v])) last_zero[v] = llz[v];
                for (int w = 0; w < NV; w++) pair[v][w] += lp[v][w];
            }
            intr_bad[0] += lib[0]; intr_bad[1] += lib[1];
        }
    }
    printf("ggml_v_expf models over all 2^32 inputs (reference: glibc exp in double)\n");
    printf("our AVX2 intrinsics vs AVX2 scalar model: %ld bitwise mismatches; AVX-512 intrinsics vs model: %ld\n\n", intr_bad[0], intr_bad[1]);
    printf("%-28s %12s %-14s %12s %-14s %11s %9s %9s %-16s %-16s\n", "variant", "max ulp(norm)", "at x", "max ulp(sub)", "at x",
           "not CR", "ovf diff", "zero diff", "min x -> inf", "max x<0 -> 0");
    for (int v = 0; v < NV; v++)
        printf("%-28s %12.6f %-14a %12.4g %-14a %11ld %9ld %9ld %-16a %-16a\n", nm[v], mx_norm[v].err, f_of(mx_norm[v].at), mx_sub[v].err,
               f_of(mx_sub[v].at), notcr[v], ovf_bad[v], zero_bad[v], f_of(first_inf[v]), f_of(last_zero[v]));
    { float a = 88.0f; while (!isinf(cr32(exp((double)a)))) a = nextafterf(a, INFINITY);
      float b = -103.0f; while (cr32(exp((double)b)) != 0.0f) b = nextafterf(b, -INFINITY);
      float c = -87.0f; while (cr32(exp((double)c)) >= 0x1p-126f) c = nextafterf(c, -INFINITY);
      printf("\n(correctly rounded binary32 exp: inf from x=%a (%.9g); 0 from x=%a (%.9g); subnormal below x=%a (%.9g))\n", a, a, b, b, c, c); }
    printf("\npairwise bitwise disagreements (NaN==NaN) over all 2^32 inputs:\n%-28s", "");
    for (int w = 0; w < NV; w++) printf(" %10.10s", nm[w]);
    printf("\n");
    for (int v = 0; v < NV; v++) { printf("%-28s", nm[v]); for (int w = 0; w < NV; w++) printf(" %10ld", v < w ? pair[v][w] : (v == w ? 0 : pair[w][v])); printf("\n"); }
    printf("\nmax-error witnesses (normal range):\n");
    for (int v = 0; v < NV; v++) printf("  %-28s x=%a (%.9g): got %a, exp(x)=%.17g\n", nm[v], f_of(mx_norm[v].at), f_of(mx_norm[v].at), mx_norm[v].got, mx_norm[v].ref);
    float sp[] = {0.0f, -0.0f, INFINITY, -INFINITY, NAN, 88.3762589f, 88.72283f, 88.7228394f, -87.33654f, -103.278931f, -103.972084f, -104.0f, -150.0f, 1e10f, -1e10f};
    printf("\nspecial inputs:\n%-14s", "x"); for (int v = 0; v < NV; v++) printf(" %13.13s", nm[v]); printf(" %13s\n", "exp (cr)");
    for (unsigned i = 0; i < sizeof sp / sizeof sp[0]; i++) {
        printf("%-14a", sp[i]); for (int v = 0; v < NV; v++) printf(" %13a", fns[v](sp[i])); printf(" %13a\n", cr32(exp((double)sp[i])));
    }
    return 0;
}
