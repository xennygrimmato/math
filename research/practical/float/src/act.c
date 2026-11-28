// SiLU, GELU-quick, GELU (tanh form) and its fp16 lookup table, expm1 and softplus ops
// (llama.cpp 115deee8).  Models are ours; sources:
//   vector SiLU      ggml-cpu/vec.h:1162-1169 (SVE), 1208-1215 (NEON), 1258-1265 (AVX-512), 1320-1327 (AVX2),
//                    1381-1388 (SSE2), 1428-1435 (VXE), 1489-1494 (RVV):  x / (1 + v_expf(0 - x))
//   scalar SiLU      vec.h:1094-1096 ggml_silu_f32 = x/(1.0f+expf(-x))  (tails of ggml_vec_silu_f32, vec.cpp:459-497)
//   vector GELU-q    vec.h:1171-1176 etc.: x / (1 + v_expf(x * -1.702f))
//   scalar GELU-q    vec.h:1060-1062 ggml_gelu_quick_f32 = x*(1.0f/(1.0f+expf(-1.702f*x)))  (tails, vec.cpp:542-582,
//                    and the fp16 table ggml_table_gelu_quick_f16, ggml-cpu.c:4047)
//   GELU             vec.h:997-999 ggml_gelu_f32; table ggml_table_gelu_f16 (ggml-cpu.c:4046) and its f32 use under
//                    GGML_GELU_FP16 (defined, vec.h:46) in ggml_vec_gelu_f32 (vec.h:1029-1044)
//   expm1 op         ggml-cpu/unary-ops.cpp:76-78 op_expm1 = expf(x) - 1.0f
//   softplus op      unary-ops.cpp:80-82 = (x > 20) ? x : log1pf(expf(x))
// All 2^32 inputs; references in double (no cancellation: SiLU/GELU written as x/(1+exp(.)) ).
#include "vexp.h"

static const float GELU_COEF_A = 0.044715f, GELU_QUICK_COEF = -1.702f, SQRT_2_OVER_PI = 0.79788456080286535587989211986876f;

typedef float (*fn_t)(float);
static inline float silu_v(fn_t ve, float x) { return x / (1.0f + ve(0.0f - x)); }
static inline float geluq_v(fn_t ve, float x) { return x / (1.0f + ve(x * GELU_QUICK_COEF)); }
static float libm_expf(float x) { return expf(x); }
static inline float silu_scalar(float x) { return x / (1.0f + expf(-x)); }
static inline float geluq_scalar(float x) { return x * (1.0f / (1.0f + expf(GELU_QUICK_COEF * x))); }
static inline float gelu_scalar(float x) { return 0.5f * x * (1.0f + tanhf(SQRT_2_OVER_PI * x * (1.0f + GELU_COEF_A * x * x))); }
static inline double gelu_ref(double x) {     // 0.5x(1+tanh z) = x/(1+exp(-2z)), with ggml's float constants
    double z = (double)SQRT_2_OVER_PI * x * (1.0 + (double)GELU_COEF_A * x * x);
    return x / (1.0 + exp(-2.0 * z));
}
static inline double silu_ref(double x) { return x / (1.0 + exp(-x)); }
static inline double geluq_ref(double x) { return x / (1.0 + exp((double)GELU_QUICK_COEF * x)); }

// fp16 helpers: binary16 RNE via _Float16 (gcc on x86-64 -mf16c: vcvtps2ph, checked in f16.c to be RNE)
static inline uint16_t h_of(float f) { _Float16 h = (_Float16)f; uint16_t u; memcpy(&u, &h, 2); return u; }
static inline float f_of_h(uint16_t u) { _Float16 h; memcpy(&h, &u, 2); return (float)h; }
static inline uint16_t h_of_d(double r) {     // correctly rounded double -> binary16, single rounding
    if (isnan(r)) return 0x7e00;
    double a = fabs(r), q;
    if (a >= 65520.0) q = INFINITY;
    else if (a < 0x1p-14) q = nearbyint(a * 0x1p24) * 0x1p-24;
    else { int e; frexp(a, &e); q = nearbyint(ldexp(a, 11 - e)) * ldexp(1.0, e - 11); }
    return h_of((float)copysign(q, r));       // q is exactly representable in binary16
}

enum { S_NEON, S_AVX512, S_SSE2NF, S_SCALAR, NS };
static const char *sn[NS] = {"vector, FMA family (NEON/SVE/AVX2/VXE/RVV)", "vector, AVX-512 (scalef)", "vector, SSE2 no FMA", "scalar (glibc expf; tails)"};

typedef struct { maxrec mx_main, mx_all; long zero_bad, notcr; } stat;

int main(void) {
    fexpa_init();
    fn_t ve[3] = {vexp_neon, vexp_avx512, vexp_sse2_nofma};
    stat st[3][NS]; memset(st, 0, sizeof st);          // [function: silu, geluq, -][variant]
    long dis_silu[NS][NS], dis_geluq[NS][NS]; memset(dis_silu, 0, sizeof dis_silu); memset(dis_geluq, 0, sizeof dis_geluq);
    maxrec mx_expm1 = {0}, mx_expm1_far = {0}, mx_softplus = {0}, mx_gelu_scalar = {0}, mx_gelu_scalar_pos = {0};
    double max_abs_gelu_tab = 0, max_rel_gelu_tab = 0; uint32_t at_abs = 0, at_rel = 0;
    long expm1_zero = 0;
    #pragma omp parallel
    {
        stat ls[3][NS]; memset(ls, 0, sizeof ls);
        long lds[NS][NS], ldg[NS][NS]; memset(lds, 0, sizeof lds); memset(ldg, 0, sizeof ldg);
        maxrec le = {0}, lef = {0}, lsp = {0}, lgs = {0}, lgsp = {0}; double lma = 0, lmr = 0; uint32_t laa = 0, lar = 0; long lez = 0;
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < NBLK; blk++)
            for (uint32_t k = 0; k < BLK; k++) {
                uint32_t u = (uint32_t)(blk << 20) | k; float x = f_of(u);
                if (isnan(x)) continue;
                double rs = silu_ref(x), rg = geluq_ref(x);
                float ys[NS], yg[NS];
                for (int v = 0; v < 3; v++) { ys[v] = silu_v(ve[v], x); yg[v] = geluq_v(ve[v], x); }
                ys[S_SCALAR] = silu_scalar(x); yg[S_SCALAR] = geluq_scalar(x);
                for (int v = 0; v < NS; v++) {
                    for (int w = v + 1; w < NS; w++) { if (u_of(ys[v]) != u_of(ys[w])) lds[v][w]++; if (u_of(yg[v]) != u_of(yg[w])) ldg[v][w]++; }
                    for (int f = 0; f < 2; f++) {
                        float y = f ? yg[v] : ys[v]; double r = f ? rg : rs; float cr = (float)r;
                        if ((y == 0.0f) != (cr == 0.0f)) ls[f][v].zero_bad++;
                        if (u_of(y) != u_of(cr)) ls[f][v].notcr++;
                        double e = ulp_err(y, r);
                        maxrec_upd(&ls[f][v].mx_all, e, u, y, r);
                        // main region: output and exp argument in range (silu: x >= -87; geluq: x >= -51)
                        if (f == 0 ? (x >= -87.0f) : (x >= -51.0f)) maxrec_upd(&ls[f][v].mx_main, e, u, y, r);
                    }
                }
                // expm1 op
                double re = expm1((double)x); float ye = expf(x) - 1.0f;
                if (isfinite(re) || isinf(ye)) { double e = ulp_err(ye, re); maxrec_upd(&le, e, u, ye, re); if (fabsf(x) >= 1.0f) maxrec_upd(&lef, e, u, ye, re); }
                if (ye == 0.0f && x != 0.0f && (float)re != 0.0f) lez++;
                // softplus op
                double rsp = (x > 20.0f) ? log1p(exp((double)x)) : log1p(exp((double)x));
                if (isinf(rsp) && x > 0) rsp = x;     // x large: softplus(x) = x to double precision
                float ysp = (x > 20.0f) ? x : log1pf(expf(x));
                maxrec_upd(&lsp, ulp_err(ysp, rsp), u, ysp, rsp);
                // scalar GELU (f32 formula with glibc tanhf)
                double rgl = gelu_ref(x); float ygl = gelu_scalar(x);
                maxrec_upd(&lgs, ulp_err(ygl, rgl), u, ygl, rgl);
                if (x >= -3.0f) maxrec_upd(&lgsp, ulp_err(ygl, rgl), u, ygl, rgl);
                // GELU f32 through the fp16 table (vec.h:1029-1044); table entry = fp16(ggml_gelu_f32(fp32(h)))
                float yt;
                if (x <= -10.0f) yt = 0.0f; else if (x >= 10.0f) yt = x;
                else { float xf = f_of_h(h_of(x)); yt = f_of_h(h_of(gelu_scalar(xf))); }
                if (isfinite(rgl)) {
                    double ea = fabs(yt - rgl); if (ea > lma) { lma = ea; laa = u; }
                    if (fabs(rgl) >= 1e-3) { double er = ea / fabs(rgl); if (er > lmr) { lmr = er; lar = u; } }
                }
            }
        #pragma omp critical
        {
            for (int f = 0; f < 2; f++) for (int v = 0; v < NS; v++) {
                maxrec_merge(&st[f][v].mx_main, &ls[f][v].mx_main); maxrec_merge(&st[f][v].mx_all, &ls[f][v].mx_all);
                st[f][v].zero_bad += ls[f][v].zero_bad; st[f][v].notcr += ls[f][v].notcr;
            }
            for (int v = 0; v < NS; v++) for (int w = 0; w < NS; w++) { dis_silu[v][w] += lds[v][w]; dis_geluq[v][w] += ldg[v][w]; }
            maxrec_merge(&mx_expm1, &le); maxrec_merge(&mx_expm1_far, &lef); maxrec_merge(&mx_softplus, &lsp);
            maxrec_merge(&mx_gelu_scalar, &lgs); maxrec_merge(&mx_gelu_scalar_pos, &lgsp); expm1_zero += lez;
            if (lma > max_abs_gelu_tab) { max_abs_gelu_tab = lma; at_abs = laa; }
            if (lmr > max_rel_gelu_tab) { max_rel_gelu_tab = lmr; at_rel = lar; }
        }
    }
    const char *fnm[2] = {"SiLU", "GELU-quick"};
    for (int f = 0; f < 2; f++) {
        printf("%s over all non-NaN 2^32 inputs (reference: double)\n", fnm[f]);
        printf("  %-46s %14s %-14s %14s %-14s %12s %12s\n", "variant", "max ulp main", "at x", "max ulp all", "at x", "0 vs nonzero", "not CR");
        for (int v = 0; v < NS; v++) {
            stat *s = &st[f][v];
            printf("  %-46s %14.6f %-14a %14.4g %-14a %12ld %12ld\n", sn[v], s->mx_main.err, f_of(s->mx_main.at), s->mx_all.err, f_of(s->mx_all.at), s->zero_bad, s->notcr);
        }
        printf("  ('main' = x >= %s; 'all' includes the region where the exp argument overflows and the quotient becomes 0)\n", f ? "-51" : "-87");
        printf("  pairwise bitwise disagreements:\n");
        for (int v = 0; v < NS; v++) for (int w = v + 1; w < NS; w++) printf("    %-46s vs %-46s %11ld\n", sn[v], sn[w], f ? dis_geluq[v][w] : dis_silu[v][w]);
        for (int v = 0; v < NS; v++) printf("  witness %-40s x=%a: got %a ref %.9g\n", sn[v], f_of(st[f][v].mx_main.at), st[f][v].mx_main.got, st[f][v].mx_main.ref);
    }
    printf("\nexpm1 op (expf(x)-1): max ulp %.4g at x=%a (got %a, expm1=%.9g); |x|>=1: max ulp %.4f at x=%a; nonzero x with result 0 but expm1 != 0: %ld\n",
           mx_expm1.err, f_of(mx_expm1.at), mx_expm1.got, mx_expm1.ref, mx_expm1_far.err, f_of(mx_expm1_far.at), expm1_zero);
    printf("  examples: x=1e-3 -> %a (expm1 %a); x=1e-8 -> %a (expm1 %a); x=-1e-8 -> %a\n", expf(1e-3f) - 1.0f, (float)expm1(1e-3), expf(1e-8f) - 1.0f, (float)expm1(1e-8), expf(-1e-8f) - 1.0f);
    printf("softplus op: max ulp %.4g at x=%a (got %a, ref %.9g)\n", mx_softplus.err, f_of(mx_softplus.at), mx_softplus.got, mx_softplus.ref);
    printf("scalar GELU ggml_gelu_f32 (glibc tanhf): max ulp all %.4g at x=%a (got %a ref %.6g); for x >= -3: %.4f ulp at x=%a\n",
           mx_gelu_scalar.err, f_of(mx_gelu_scalar.at), mx_gelu_scalar.got, mx_gelu_scalar.ref, mx_gelu_scalar_pos.err, f_of(mx_gelu_scalar_pos.at));
    printf("GELU f32 through the fp16 table: max abs error %.4g at x=%a; max relative error (|gelu|>=1e-3) %.4g at x=%a\n",
           max_abs_gelu_tab, f_of(at_abs), max_rel_gelu_tab, f_of(at_rel));

    // ---------- fp16 tables: entry vs correctly rounded fp16 of the exact function ----------
    long g1 = 0, g4 = 0, gbig = 0, gmaxfin = 0; int gwfin = -1; float gxlo = INFINITY, gxhi = -INFINITY;
    long gbad = 0, gqbad = 0, gfrag = 0, gqfrag = 0, gmax = 0, gqmax = 0; int gw = -1, gqw = -1;
    for (uint32_t h = 0; h < 65536; h++) {
        float f = f_of_h((uint16_t)h); if (isnan(f)) continue;
        uint16_t t = h_of(gelu_scalar(f)), tq = h_of(geluq_scalar(f));
        double rg = gelu_ref(f), rq = geluq_ref(f);
        uint16_t c = isinf(f) ? h_of(gelu_scalar(f)) : h_of_d(rg), cq = isinf(f) ? h_of(geluq_scalar(f)) : h_of_d(rq);
        if (isinf(f) && f < 0) { c = 0x8000; cq = 0x8000; }
        int dg = abs((int)(int16_t)(t ^ ((t & 0x8000) ? 0x7fff : 0)) - (int)(int16_t)(c ^ ((c & 0x8000) ? 0x7fff : 0)));
        int dq = abs((int)(int16_t)(tq ^ ((tq & 0x8000) ? 0x7fff : 0)) - (int)(int16_t)(cq ^ ((cq & 0x8000) ? 0x7fff : 0)));
        if ((t & 0x7fff) == 0 && (c & 0x7fff) == 0) dg = 0;
        if ((tq & 0x7fff) == 0 && (cq & 0x7fff) == 0) dq = 0;
        if (dg) { gbad++; if (dg > gmax) { gmax = dg; gw = (int)h; }
                  if (dg == 1) g1++; else if (dg <= 4) g4++; else gbig++;
                  if (f < gxlo) gxlo = f; if (f > gxhi) gxhi = f;
                  if (!isinf(f) && dg > gmaxfin) { gmaxfin = dg; gwfin = (int)h; } }
        if (dq) { gqbad++; if (dq > gqmax) { gqmax = dq; gqw = (int)h; } }
        // fragility: fp32 value within 2^-6 fp16 ulp of an fp16 rounding midpoint (another libm could flip it)
        float g32 = gelu_scalar(f), q32 = geluq_scalar(f);
        if (isfinite(g32) && g32 != 0) { uint16_t a = h_of(g32); double ul = fabs(f_of_h(a ^ 1) - f_of_h(a)); double mid = fabs(g32 - f_of_h(a)); if (fabs(mid - ul / 2) < ul / 64) gfrag++; }
        if (isfinite(q32) && q32 != 0) { uint16_t a = h_of(q32); double ul = fabs(f_of_h(a ^ 1) - f_of_h(a)); double mid = fabs(q32 - f_of_h(a)); if (fabs(mid - ul / 2) < ul / 64) gqfrag++; }
    }
    printf("\nfp16 tables (all 63490 non-NaN fp16 inputs), entry vs correctly rounded fp16 of the exact function:\n");
    printf("  ggml_table_gelu_f16:       %ld entries differ, max %ld fp16 ulp at h=0x%04x (x=%g)\n", gbad, gmax, gw, gw >= 0 ? f_of_h(gw) : 0);
    printf("    gelu table mismatches: %ld by 1 fp16 ulp, %ld by 2-4, %ld by more; x range [%g, %g]; largest finite-x mismatch %ld ulp at h=0x%04x (x=%g): table 0x%04x, correct 0x%04x\n",
           g1, g4, gbig, gxlo, gxhi, gmaxfin, gwfin, gwfin >= 0 ? f_of_h(gwfin) : 0, gwfin >= 0 ? h_of(gelu_scalar(f_of_h(gwfin))) : 0, gwfin >= 0 ? h_of_d(gelu_ref(f_of_h(gwfin))) : 0);
    printf("    table[-inf]: gelu 0x%04x, gelu-quick 0x%04x (limit is -0)\n", h_of(gelu_scalar(-INFINITY)), h_of(geluq_scalar(-INFINITY)));
    printf("  ggml_table_gelu_quick_f16: %ld entries differ, max %ld fp16 ulp at h=0x%04x (x=%g)\n", gqbad, gqmax, gqw, gqw >= 0 ? f_of_h(gqw) : 0);
    printf("  entries whose fp32 value lies within 1/64 fp16 ulp of a rounding midpoint (libm-dependent): gelu %ld, gelu-quick %ld\n", gfrag, gqfrag);

    // ---------- vector exp on the softmax domain x <= 0 ----------
    fn_t vv[5] = {vexp_neon, vexp_avx512, vexp_sse2_nofma, vexp_sve_fexpa, libm_expf}; const char *vvn[5] = {"FMA family", "AVX-512", "SSE2 no FMA", "SVE FEXPA", "glibc expf"};
    printf("\nexp on the softmax/flash-attention domain (x <= 0, outputs >= 2^-126), max ulp:\n");
    for (int v = 0; v < 5; v++) {
        maxrec m = {0};
        #pragma omp parallel
        {
            maxrec lm = {0};
            #pragma omp for schedule(dynamic, 4096)
            for (int64_t a = 0x80000000ll; a <= 0xff800000ll; a++) {
                float x = f_of((uint32_t)a); double r = exp((double)x); if (r < 0x1p-126) continue;
                maxrec_upd(&lm, ulp_err(vv[v](x), r), (uint32_t)a, vv[v](x), r);
            }
            #pragma omp critical
            maxrec_merge(&m, &lm);
        }
        printf("  %-12s %.6f ulp at x=%a\n", vvn[v], m.err, f_of(m.at));
    }
    return 0;
}
