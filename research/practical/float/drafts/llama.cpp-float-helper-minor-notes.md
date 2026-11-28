# DRAFT (not filed) — small accuracy/special-value notes on ggml-cpu float helpers

ggml-org/llama.cpp at `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d`. All numbers are from exhaustive runs (all 2^32
binary32 inputs) of our scalar models of the code, with the documented instruction semantics; the x86 models were
also checked bit-for-bit against our own intrinsics transcription on an AVX-512 machine. Upstream code was not built.
These are low-impact; they could go into one issue or be left as notes.

1. **AVX-512 `ggml_v_expf` error comment.** `ggml-cpu/vec.h:1227` (copied from the Arm routine) says "maximum error
   is 1.45358 plus 0.5 ulps" (1.95358 ulp). That bound holds exactly for the NEON/SVE/AVX2/SSE2+FMA/VXE/RVV variants
   (measured maximum 1.953580 ulp at x = −0x1.4cb74ap+2), but the AVX-512 variant rounds `1 + c1·b` before
   `_mm512_scalef_ps` (line 1247) and reaches **2.237783 ulp** at x = −0x1.238b92p+2 (−4.5553937; result
   0x1.586752p-7, exp(x) = 0.0105103615…). The SSE2 build without FMA (MADD128 unfused, line 1347) reaches 1.993498 ulp
   at x = 0x1.049eap+4. Suggest updating the comments.

2. **SVE `exp_ps_sve` (vec.h:1106-1135, used by the Mamba-1 SSM scan, ops.cpp:10331).** Maximum error 65.42 ulp
   (x = −0x1.5242cap+6 ≈ −84.565; got 0x1.ff5a76p-123, exp = 0x1.ff59f4p-123) because `x·log2(e)` is rounded to
   binary32 without a Cody–Waite split. It returns NaN for x = ±inf and for |x| ≥ ~2.36e38 (x·log2e overflows, then
   `t0 − floor(t0)` = inf − inf): 5,148,137 positive inputs whose exp is +inf and 5,149,556 negative inputs whose exp
   is 0. FEXPA modelled with the Arm pseudocode table (checked equal to QEMU's copy).

3. **SiLU / GELU-quick at −inf, and the fp16 GELU tables.** `x/(1+exp(−x))` gives −inf/inf = NaN at x = −inf in
   every path (vector and scalar), and `ggml_table_gelu_f16[0xfc00]` and `ggml_table_gelu_quick_f16[0xfc00]` hold
   NaN (0xfe00), so `ggml_vec_gelu_f16`/`gelu_quick_f16` map −inf to NaN; the limit is −0. (The f32 GELU path is
   protected by its `x <= -10` branch.) Apart from −inf, 273 of the 63,488 finite entries of `ggml_table_gelu_f16`
   differ from the correctly rounded fp16 GELU (266 by 1 ulp, 7 by 2 ulp, all for x ≤ 0.354, largest at
   x = −4.72656: 0x8018 vs 0x8016) because `1 + tanhf(z)` cancels for negative x; the GELU-quick table has no
   finite-entry errors. ~1,800 entries of each table lie within 1/64 fp16 ulp of a rounding midpoint of the fp32
   value, so another libm (`tanhf`/`expf`) can change them: the tables are not portable bit-for-bit across libms.

4. **x86 `quantize_row_q8_0`/`q8_1` can emit −128.** Exhaustive over every positive finite amax: when
   0 < amax < 127/FLT_MAX ≈ 3.73e-37, `id = 127.f/maxScalar` is +inf (x86/quants.c:337), `_mm256_cvtps_epi32` gives
   0x80000000 for inf and for 0·inf = NaN, and the saturating packs store −128 in all 32 bytes (d is stored as fp16 0,
   so dequantised values are 0). A block containing ±inf also gives −128 for the inf element. For every amax with a
   finite nonzero id, all architectures' variants give exactly ±127 at ±amax (WASM: ±126/127, see the separate WASM
   draft), so −128 never appears from finite non-degenerate blocks.

5. **`quantize_row_q8_K_ref` assertion on tiny blocks.** For a block whose signed extreme m satisfies
   0 < |m| < 3.73e-37, `iscale = -127.f/max` is ±inf and `nearest_int` (ggml-quants.c:630) receives ±inf/NaN, so its
   `assert(fabsf(fval) <= 4194303.f)` fails in debug builds (release stores 0s). The RVV and WASM `quantize_row_q8_K`
   store −128/127 for such blocks. Related to earlier reports of the same assertion on all-zero blocks (issue 2982,
   PR 3010), not the same input.

6. **Position-dependent results inside one row** (by design, for the record): `ggml_vec_silu_f32`,
   `ggml_vec_soft_max_f32`, `ggml_vec_gelu_quick_f32` and `ggml_fp32_to_bf16_row` use the SIMD kernel for the first
   ⌊n/W⌋·W elements and the scalar libm/reference formula for the tail, so the same value can map to different bits
   depending on its index (e.g. SiLU: 51.7·10^6 of 2^32 inputs differ between the AVX2 kernel and the glibc tail; bf16:
   the AVX512-BF16 body flushes 16,711,678 subnormal inputs that the scalar tail rounds).

Searched: issues/PRs for "ggml_v_expf ulp", "exp_ps_sve" (only the introducing PR 13882), "gelu nan infinity",
"nearest_int assert" (2982, 3010: zero blocks). PR 7551 (AVX-512 exp) does not state an error bound.
