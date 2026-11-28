// Activation quantisers Q8_0 / Q8_K and the nearest_int rounding trick (llama.cpp 115deee8).
// Element models (our own; instruction semantics from the ISA manuals):
//   REF    ggml-quants.c:273-296   d=amax/127, id=d?1/d:0, q=(int8_t)roundf(x*id)  [float->int8 out of range is UB in C;
//                                 modelled as x86-64 gcc lowers it: cvttss2si then keep the low byte]
//   X86    arch/x86/quants.c:302-397 (AVX/AVX2)  id=127/amax; roundps(RNE); cvtps2dq (NaN/out of range -> 0x80000000);
//                                 packssdw + packsswb (saturating)
//   ARM    arch/arm/quants.c:43-85   id as REF; vcvtnq_s32_f32 (RNE, saturating, NaN->0); int32 -> int8 by truncation
//   RVV    arch/riscv/quants.c:32-70 id as REF; vfncvt.x.f.w to int16 (frm=RNE, saturating, NaN->+max); vncvt (truncation)
//   WASM   arch/wasm/quants.c:41-85  id as REF; i32x4.trunc_sat_f32x4 (toward zero, saturating, NaN->0); truncation to int8
//   PPC    arch/powerpc/quants.c:41-85 id as REF; vec_round (RNE if lowered to vrfin, ties-away if xvrspi: both modelled);
//                                 vec_cts (saturating, NaN->0); vec_pack (modulo)
//   S390   arch/s390/quants.c       id as REF; vfisb M5=1 (round to nearest, ties away); vec_signed (saturating);
//                                 vec_packs (saturating)
//   LASX   arch/loongarch/quants.c:448-521 id=127/amax; xvftintrne (RNE, saturating); saturating packs
#include "common.h"

static inline int32_t cvt_x86(float f) { if (isnan(f) || f >= 2147483648.0f || f < -2147483648.0f) return INT32_MIN; return (int32_t)f; }
static inline int32_t cvt_sat(float f, int32_t nanval) { if (isnan(f)) return nanval; if (f >= 2147483648.0f) return INT32_MAX; if (f < -2147483648.0f) return INT32_MIN; return (int32_t)f; }
static inline int32_t sat(int32_t v, int32_t lo, int32_t hi) { return v < lo ? lo : (v > hi ? hi : v); }
static inline float rne(float f) { return rintf(f); }            // default rounding mode = RNE
static inline float away(float f) { return roundf(f); }

enum { REF, X86, ARM, RVV, WASM, PPC_RNE, PPC_AWAY, S390, LASX, NQ };
static const char *qn[NQ] = {"ref (scalar)", "x86 AVX/AVX2", "ARM NEON", "RISC-V RVV", "WASM SIMD", "POWER9 (vrfin)", "POWER9 (xvrspi)", "s390 VXE", "LoongArch LASX"};

static inline float id_ref(float amax) { float d = amax / 127.0f; return d ? 1.0f / d : 0.0f; }
static inline float id_127(float amax) { return amax != 0.0f ? 127.0f / amax : 0.0f; }

static inline int q_elem(int v, float x, float idr, float id1) {
    switch (v) {
    case REF:      return (int8_t)cvt_x86(roundf(x * idr));
    case X86:      return sat(sat(cvt_x86(rne(x * id1)), -32768, 32767), -128, 127);
    case ARM:      return (int8_t)cvt_sat(rne(x * idr), 0);
    case RVV:      { float r = rne(x * idr); int32_t t = isnan(r) ? 32767 : (r >= 32767.0f ? 32767 : (r <= -32768.0f ? -32768 : (int32_t)r)); return (int8_t)t; }
    case WASM:     return (int8_t)cvt_sat(x * idr, 0);   // truncation toward zero
    case PPC_RNE:  return (int8_t)cvt_sat(rne(x * idr), 0);
    case PPC_AWAY: return (int8_t)cvt_sat(away(x * idr), 0);
    case S390:     return sat(sat(cvt_sat(away(x * idr), INT32_MIN), -32768, 32767), -128, 127);
    case LASX:     return sat(sat(cvt_sat(rne(x * id1), INT32_MIN), -32768, 32767), -128, 127);
    }
    return 0;
}

// ---- Q8_K ----
static inline int nearest_int(float fval) {                    // ggml-quants.c:630-635 (assert omitted)
    float val = fval + 12582912.f; int i; memcpy(&i, &val, 4);
    return (i & 0x007fffff) - 0x00400000;
}
enum { KREF, KRVV, KWASM, NK };
static const char *kn[NK] = {"ref (x86, ARM, others)", "RISC-V RVV", "WASM SIMD"};
// q of element x given the signed extreme m (iscale = -127/m)
static inline int qk_elem(int v, float x, float m) {
    float iscale = -127.0f / m;
    switch (v) {
    case KREF:  { int t = nearest_int(iscale * x); return (int8_t)(t < 127 ? t : 127); }   // MIN(127, v), stored to int8
    case KRVV:  { int32_t t = cvt_sat(rne(iscale * x), INT32_MAX); return sat(sat(t, -32768, 32767), -128, 127); }  // vfcvt RNE, vnclip x2
    case KWASM: { int32_t t = cvt_sat(rne(iscale * x), 0); return sat(sat(t, -32768, 32767), -128, 127); }       // nearest, trunc_sat, narrow
    }
    return 0;
}

// xorshift + Box-Muller for the sampled experiment
static inline uint64_t xs64(uint64_t *s) { uint64_t x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return *s = x; }
static inline double unif(uint64_t *s) { return ((xs64(s) >> 11) + 0.5) * 0x1p-53; }
static inline float gauss(uint64_t *s) { return (float)(sqrt(-2 * log(unif(s))) * cos(6.283185307179586 * unif(s))); }
static inline float to_f16_prec(float f) { return (float)(_Float16)f; }
static inline float to_bf16_prec(float f) { uint32_t u = u_of(f); u = (u + 0x7fff + ((u >> 16) & 1)) & 0xffff0000u; return f_of(u); }

int main(void) {
    // ---------- 1. endpoints: every positive finite amax, x = +amax and -amax ----------
    long badpos[NQ] = {0}, badneg[NQ] = {0}, m128[NQ] = {0}, idfin_bad[NQ] = {0};
    uint32_t wit[NQ], witfin[NQ]; for (int v = 0; v < NQ; v++) wit[v] = witfin[v] = 0;
    #pragma omp parallel
    {
        long lp[NQ] = {0}, ln[NQ] = {0}, lm[NQ] = {0}, lf[NQ] = {0}; uint32_t lw[NQ] = {0}, lwf[NQ] = {0};
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < 2040; blk++)          // 0x00000001 .. 0x7f7fffff
            for (uint32_t k = 0; k < BLK; k++) {
                uint32_t a = (uint32_t)(blk << 20) | k;
                if (a == 0 || a > 0x7f7fffffu) continue;
                float amax = f_of(a), idr = id_ref(amax), id1 = id_127(amax);
                for (int v = 0; v < NQ; v++) {
                    int qp = q_elem(v, amax, idr, id1), qm = q_elem(v, -amax, idr, id1);
                    int idfinite = (v == X86 || v == LASX) ? isfinite(id1) : isfinite(idr);
                    if (qp != 127 && !(v == WASM && qp == 126)) { lp[v]++; if (!lw[v]) lw[v] = a; if (idfinite) { lf[v]++; if (!lwf[v]) lwf[v] = a; } }
                    if (qm != -127 && !(v == WASM && qm == -126)) { ln[v]++; if (!lw[v]) lw[v] = a; if (idfinite) { lf[v]++; if (!lwf[v]) lwf[v] = a; } }
                    if (qp == -128 || qm == -128) lm[v]++;
                }
            }
        #pragma omp critical
        for (int v = 0; v < NQ; v++) {
            badpos[v] += lp[v]; badneg[v] += ln[v]; m128[v] += lm[v]; idfin_bad[v] += lf[v];
            if (lw[v] && (!wit[v] || lw[v] < wit[v])) wit[v] = lw[v];
            if (lwf[v] && (!witfin[v] || lwf[v] < witfin[v])) witfin[v] = lwf[v];
        }
    }
    printf("Q8_0/Q8_1 element quantiser, every positive finite amax (2^31 - 2^23 - 1 values), x = +amax and x = -amax:\n");
    printf("%-18s %12s %12s %12s %14s %-14s %s\n", "variant", "q(+amax)!=127", "q(-amax)!=-127", "emits -128", "with finite id", "first amax", "first amax with finite id");
    for (int v = 0; v < NQ; v++)
        printf("%-18s %12ld %12ld %12ld %14ld %-14a %a\n", qn[v], badpos[v], badneg[v], m128[v], idfin_bad[v], wit[v] ? f_of(wit[v]) : 0.0f, witfin[v] ? f_of(witfin[v]) : 0.0f);
    printf("(WASM truncates, so +-126 at the endpoint is counted as normal for it)\n");
    float tiny[] = {0x1p-125f, 3.7e-37f, 3.8e-37f, 1e-37f, 1e-40f, 0x1p-142f, 0x1p-149f};
    printf("degenerate blocks (all 32 values in [-amax, amax]); q for x = amax, -amax, 0:\n");
    for (int i = 0; i < 7; i++) {
        float a = tiny[i]; printf("  amax=%-12a d=%-12a id_ref=%-10a id_127=%-10a :", a, a / 127.0f, id_ref(a), id_127(a));
        for (int v = 0; v < NQ; v++) printf(" %s %d/%d/%d;", qn[v], q_elem(v, a, id_ref(a), id_127(a)), q_elem(v, -a, id_ref(a), id_127(a)), q_elem(v, 0.0f, id_ref(a), id_127(a)));
        printf("\n");
    }
    float infblk = INFINITY;
    printf("block containing +inf (amax=inf): q for x = 1.0, 0.0, inf:");
    for (int v = 0; v < NQ; v++) printf(" %s %d/%d/%d;", qn[v], q_elem(v, 1.0f, id_ref(infblk), id_127(infblk)), q_elem(v, 0.0f, id_ref(infblk), id_127(infblk)), q_elem(v, INFINITY, id_ref(infblk), id_127(infblk)));
    printf("\n");

    // ---------- 2. exhaustive over x for fixed amax ----------
    float amaxes[] = {1.0f, 127.0f, 0.1f, 1000.0f, 3.0f};
    for (int ai = 0; ai < 5; ai++) {
        float amax = amaxes[ai], idr = id_ref(amax), id1 = id_127(amax);
        long diff[NQ] = {0}, ties[2] = {0}; uint32_t wx[NQ] = {0};
        uint32_t top = u_of(amax);
        #pragma omp parallel
        {
            long ld[NQ] = {0}, lt[2] = {0}; uint32_t lwx[NQ] = {0};
            #pragma omp for schedule(dynamic, 4096)
            for (int64_t a = 0; a <= (int64_t)top; a++)
                for (int s = 0; s < 2; s++) {
                    float x = f_of((uint32_t)a | (s ? 0x80000000u : 0));
                    int r = q_elem(REF, x, idr, id1);
                    float pr = x * idr; if (pr - truncf(pr) == 0.5f || pr - truncf(pr) == -0.5f) lt[0]++;
                    float p1 = x * id1; if (p1 - truncf(p1) == 0.5f || p1 - truncf(p1) == -0.5f) lt[1]++;
                    for (int v = 1; v < NQ; v++) if (q_elem(v, x, idr, id1) != r) { ld[v]++; if (!lwx[v]) lwx[v] = u_of(x); }
                }
            #pragma omp critical
            for (int v = 0; v < NQ; v++) { diff[v] += ld[v]; if (lwx[v] && !wx[v]) wx[v] = lwx[v]; if (v < 2) ties[v] += lt[v]; }
        }
        printf("\namax=%g (id_ref=%a, id_127=%a): all %ld x in [-amax,amax]; x*id_ref exact ties %ld, x*id_127 exact ties %ld\n",
               amax, idr, id1, 2 * ((long)top + 1), ties[0], ties[1]);
        for (int v = 1; v < NQ; v++) {
            printf("  %-18s differs from ref on %11ld inputs", qn[v], diff[v]);
            if (diff[v]) { float x = f_of(wx[v]); printf("  e.g. x=%a: x*id_ref=%a ref %d, %s %d (x*id_127=%a)", x, x * idr, q_elem(REF, x, idr, id1), qn[v], q_elem(v, x, idr, id1), x * id1); }
            printf("\n");
        }
    }

    // ---------- 3. sampled blocks ----------
    const char *dist[] = {"gaussian fp32", "gaussian rounded to fp16", "gaussian rounded to bf16"};
    for (int di = 0; di < 3; di++) {
        long el = 0, eld[NQ] = {0}, blkd[NQ] = {0}, nblk = 0; double err_sum[NQ] = {0}, err_signed[NQ] = {0};
        #pragma omp parallel
        {
            uint64_t s = 0x9E3779B97F4A7C15ull ^ (uint64_t)(omp_get_thread_num() + 1) * 0xD1B54A32D192ED03ull ^ (uint64_t)di;
            long lel = 0, leld[NQ] = {0}, lblkd[NQ] = {0}, lnb = 0; double les[NQ] = {0}, lss[NQ] = {0};
            #pragma omp for
            for (int b = 0; b < 4000000; b++) {
                float x[32], amax = 0;
                for (int j = 0; j < 32; j++) { float g = gauss(&s); x[j] = di == 0 ? g : (di == 1 ? to_f16_prec(g) : to_bf16_prec(g)); amax = fmaxf(amax, fabsf(x[j])); }
                float idr = id_ref(amax), id1 = id_127(amax), d = amax / 127.0f;
                int any[NQ] = {0};
                for (int j = 0; j < 32; j++) {
                    int r = q_elem(REF, x[j], idr, id1);
                    for (int v = 0; v < NQ; v++) {
                        int q = q_elem(v, x[j], idr, id1);
                        if (q != r) { leld[v]++; any[v] = 1; }
                        les[v] += fabs(q * (double)d - x[j]) / d; lss[v] += (q * (double)d - x[j]) / d * (x[j] > 0 ? 1 : -1);
                    }
                    lel++;
                }
                for (int v = 0; v < NQ; v++) lblkd[v] += any[v];
                lnb++;
            }
            #pragma omp critical
            { el += lel; nblk += lnb; for (int v = 0; v < NQ; v++) { eld[v] += leld[v]; blkd[v] += lblkd[v]; err_sum[v] += les[v]; err_signed[v] += lss[v]; } }
        }
        printf("\nsampled: %ld blocks of 32 (%s)\n  %-18s %14s %14s %16s %18s\n", nblk, dist[di], "variant", "elements != ref", "blocks != ref", "mean |q*d-x|/d", "mean signed toward-zero bias");
        for (int v = 0; v < NQ; v++) printf("  %-18s %14.3e %14.3e %16.5f %18.5f\n", qn[v], (double)eld[v] / el, (double)blkd[v] / nblk, err_sum[v] / el, err_signed[v] / el);
    }

    // ---------- 4. nearest_int over all 2^32 ----------
    long ok = 0, bad_in = 0, beyond = 0; uint32_t wbad = 0;
    #pragma omp parallel for reduction(+:ok,bad_in,beyond) schedule(dynamic, 1)
    for (int64_t blk = 0; blk < NBLK; blk++)
        for (uint32_t k = 0; k < BLK; k++) {
            uint32_t u = (uint32_t)(blk << 20) | k; float f = f_of(u);
            if (fabsf(f) <= 4194303.f) { if (nearest_int(f) == (int)rintf(f)) ok++; else { bad_in++; wbad = u; } }
            else beyond++;
        }
    printf("\nnearest_int (x + 12582912.f trick) vs rintf (RNE) for all |x| <= 4194303 (its asserted domain): %ld agree, %ld disagree%s",
           ok, bad_in, bad_in ? "" : "\n");
    if (bad_in) printf(" (e.g. 0x%08x)\n", wbad);
    printf("  outside the domain (%ld patterns incl. inf/NaN): nearest_int(4194304)=%d, (4194304.5)=%d, (8388608)=%d, (-4194305)=%d, (inf)=%d, (NaN)=%d\n",
           beyond, nearest_int(4194304.f), nearest_int(4194304.5f), nearest_int(8388608.f), nearest_int(-4194305.f), nearest_int(INFINITY), nearest_int(NAN));

    // ---------- 5. Q8_K endpoints over all signed finite nonzero extremes ----------
    long kbad[NK] = {0}, km128[NK] = {0}, kbad_fin[NK] = {0}; uint32_t kw[NK] = {0}, kwf[NK] = {0};
    #pragma omp parallel
    {
        long lb[NK] = {0}, lm[NK] = {0}, lbf[NK] = {0}; uint32_t lw[NK] = {0}, lwf[NK] = {0};
        #pragma omp for schedule(dynamic, 1)
        for (int64_t blk = 0; blk < NBLK; blk++)
            for (uint32_t k = 0; k < BLK; k++) {
                uint32_t u = (uint32_t)(blk << 20) | k; float m = f_of(u);
                if (!isfinite(m) || m == 0.0f) continue;
                int fin = isfinite(-127.0f / m);
                for (int v = 0; v < NK; v++) {
                    int a = qk_elem(v, m, m), b = qk_elem(v, -m, m);
                    if (a != -127 || b != 127) { lb[v]++; if (!lw[v] || u < lw[v]) lw[v] = u; if (fin) { lbf[v]++; if (!lwf[v] || u < lwf[v]) lwf[v] = u; } }
                    if (a == -128 || b == -128) lm[v]++;
                }
            }
        #pragma omp critical
        for (int v = 0; v < NK; v++) { kbad[v] += lb[v]; km128[v] += lm[v]; kbad_fin[v] += lbf[v]; if (lw[v] && (!kw[v] || lw[v] < kw[v])) kw[v] = lw[v]; if (lwf[v] && (!kwf[v] || lwf[v] < kwf[v])) kwf[v] = lwf[v]; }
    }
    printf("\nQ8_K, every finite nonzero signed extreme m (iscale=-127/m), elements x=m and x=-m:\n");
    for (int v = 0; v < NK; v++)
        printf("  %-24s endpoints not (-127,127): %ld (with finite iscale: %ld%s%a); emits -128: %ld; first m %a\n", kn[v], kbad[v], kbad_fin[v],
               kbad_fin[v] ? ", first " : "", kbad_fin[v] ? f_of(kwf[v]) : 0.0f, km128[v], kw[v] ? f_of(kw[v]) : 0.0f);
    float mt[] = {3.7e-37f, -3.7e-37f, 1e-38f};
    for (int i = 0; i < 3; i++) printf("  m=%a: iscale=%a; nearest_int(iscale*m)=%d (assert |.|<=4194303 %s); ref q(m)=%d q(-m)=%d q(0)=%d; RVV %d/%d/%d; WASM %d/%d/%d\n",
        mt[i], -127.0f / mt[i], nearest_int(-127.0f / mt[i] * mt[i]), fabsf(-127.0f / mt[i] * mt[i]) <= 4194303.f ? "holds" : "FAILS",
        qk_elem(KREF, mt[i], mt[i]), qk_elem(KREF, -mt[i], mt[i]), qk_elem(KREF, 0, mt[i]), qk_elem(KRVV, mt[i], mt[i]), qk_elem(KRVV, -mt[i], mt[i]), qk_elem(KRVV, 0, mt[i]),
        qk_elem(KWASM, mt[i], mt[i]), qk_elem(KWASM, -mt[i], mt[i]), qk_elem(KWASM, 0, mt[i]));
    return 0;
}
