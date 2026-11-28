# Exhaustive checks of float helper kernels in LLM inference runtimes (28 Nov 2026)

Saved by the coordinating session from the checking agent's final report, unchanged apart from this line. The coordinating session re-fetched the WASM file and confirmed the lines quoted for D1.

Nothing here was filed upstream, and no upstream code was built or run. **Every result is for my own replicas of the algorithms**: scalar models written from the quoted source lines and the documented instruction semantics, run over the whole input space on a 4-core x86-64 machine.

Independent checks:
- The x86 models match my own intrinsics code (AVX2, AVX-512, F16C, AVX512-BF16) bit for bit on all 2^32 inputs.
- The x87 model matches my replica compiled with `-mfpmath=387` on all 2^32 inputs.
- The fp16 integer reference and the ggml portable replica agree with numpy on all 2^32 non-NaN inputs.

Non-x86 variants (NEON, SVE, RVV, VXE, WASM, POWER, LoongArch) are emulations of the ISA documentation and were not run on that hardware. No person has checked this report.

Evidence tags:
- **[E]**: exhaustive run of the replica over the whole stated domain.
- **[E+hw]**: as [E], and also matched by the instruction itself on this CPU.
- **[S]**: sampled.
- **[R]**: reading only.

## Commits read

| project | commit | files |
|---|---|---|
| llama.cpp / ggml | `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d` | `ggml-impl.h`, `ggml.c`, `ggml-quants.c`, `ggml-cpu/{simd-mappings.h, vec.h, vec.cpp, ggml-cpu.c, ops.cpp, unary-ops.cpp, quants.c}`, `ggml-cpu/arch/{x86,arm,riscv,wasm,powerpc,s390,loongarch}/quants.c` |
| ncnn | `e8a008917ed6e477b14abf48ccb3a95fe6a778f6` | `src/mat.cpp`, `src/mat.h` |
| XNNPACK | `4c8a38ea120c01b5970f9b86371c25f3695828c6` | `src/xnnpack/math.h`, `src/xnnpack/fp16.h` |
| QEMU (FEXPA table only, read as data) | `9751c62358073580cbf330a4df22077a7c6a407c` | `target/arm/tcg/sve_helper.c` |

ONNX Runtime's float16 header was not reachable (404 at the expected path, and `git ls-remote` asked for credentials). MNN was not read.

## Discrepancies (most important first)

| # | what | one-input witness | evidence | status |
|---|---|---|---|---|
| D1 | **llama.cpp WASM `quantize_row_q8_0` / `q8_1` truncate toward zero** (`arch/wasm/quants.c:73` and `:120`: `wasm_i32x4_trunc_sat_f32x4` with no rounding step). Every other path rounds to nearest, including WASM Q8_K in the same file. 49% of Gaussian activations get a different code. Mean error is 0.490 quantisation steps instead of 0.242, biased toward zero by −0.49 steps. | Block with amax = 127 (so d = id = 1) containing 1.9: reference stores 2, WASM stores 1. | [E] for fixed amax ∈ {0.1, 1, 3, 127, 1000}: 71–75·10^6 x values differ each. [S] 4·10^6 blocks. | **Appears new.** The code dates from 2023. Draft written. |
| D2 | **Portable fp32→fp16 under x87 excess precision** (`ggml-impl.h:438-462`; the same algorithm is in Maratyszcza/FP16 and XNNPACK `fp16.h`). Overflow to inf relies on the binary32 multiply `fabsf(f)*0x1p112f` overflowing. With `FLT_EVAL_METHOD==2`, every finite \|f\| in [0x1.002002p+16, 0x1.fffffep+125] gives a NaN or a wrong finite value: 1,828,646,904 inputs. | 100000.0f → 0x7e1a (a NaN); 1e30f → 0x4a50 (12.625); both should be 0x7c00 (inf). | [E] model. My replica compiled with `gcc -O2 -mfpmath=387` equals the model on all 2^32, in both excess-precision modes. | Appears new (searched llama.cpp and FP16). Affects only x87 builds (32-bit without SSE2 math, MSVC `/arch:IA32`). Draft written. |
| D3 | **expm1 op is `expf(x)-1.0f`** (`unary-ops.cpp:76-78`). 1,719,664,639 nonzero inputs return 0 where expm1 is nonzero. | x = 1e-8 → 0 (expm1 = 0x1.5798eep-27). | [E] | **Known:** PR 23759, closed without merging. |
| D4 | **AVX-512 `ggml_v_expf` exceeds the bound in its comment.** `vec.h:1227` claims 1.45358 + 0.5 ulp. The variant rounds `1 + c1·b` before `scalef` (line 1247) and reaches **2.237783 ulp**. SSE2 without FMA (line 1347) reaches 1.993498 ulp. NEON, SVE, AVX2, VXE and RVV meet the bound exactly (1.953580 ulp). | x = −0x1.238b92p+2: result 0x1.586752p-7, exp = 0.0105103615. Rechecked with 200-bit mpmath. | [E+hw] | Appears new (comment only; PR 7551 states no bound). Minor-notes draft, item 1. |
| D5 | **SVE `exp_ps_sve`** (used only by the Mamba-1 scan, `ops.cpp:10331`). Maximum error 65.42 ulp, because `x·log2e` is rounded with no Cody–Waite split. Returns NaN for ±inf and for \|x\| ≳ 2.36e38: 5,148,137 positive and 5,149,556 negative inputs. FEXPA was modelled with the Arm table, which matches QEMU's copy. | x = −0x1.5242cap+6: result 0x1.ff5a76p-123, exact 0x1.ff59f4p-123. x = −inf → NaN. | [E] | Appears new (search finds only the introducing PR 13882). Minor-notes item 2. |
| D6 | **x86 AVX/AVX2 Q8_0 and Q8_1 can emit −128.** When 0 < amax < 3.73e-37, `id = 127.f/amax` is inf; `cvtps2dq` gives 0x80000000; the saturating packs store −128. A block containing ±inf gives −128 for that element. The stored d is fp16 0, so the dequantised values are 0 and the effect is numerically harmless. | amax = 2^-125: all 32 codes are −128, including for x = 0. | [E] over all 2^31 positive finite amax | Appears new, benign. Minor-notes item 4. |
| D7 | **`quantize_row_q8_K_ref` debug assertion** on blocks with 0 < \|max\| < 3.73e-37: `iscale` is ±inf, and `nearest_int`'s `assert(fabsf(fval) <= 4194303.f)` fails. Release builds store 0s. RVV and WASM Q8_K store −128/127 for such blocks. | m = 0x1.f79e2ep-122 | [E] | Related reports exist (issue 2982, PR 3010) but for all-zero blocks, not this input. Minor-notes item 5. |
| D8 | **SiLU and GELU-quick return NaN at −inf** in every path, vector and scalar; the limit is −0. Entry 0xfc00 of both fp16 tables (`ggml_table_gelu_f16`, `ggml_table_gelu_quick_f16`) is NaN (0xfe00). Separately, 273 finite GELU-table entries are 1–2 fp16 ulp away from the correctly rounded GELU (cancellation in `1+tanhf`, all for x ≤ 0.354). | GELU table at h = 0xc4ba (x = −4.72656): 0x8018, correct 0x8016. | [E] | Appears new. Minor-notes item 3. |
| D9 | **ncnn `float32_to_bfloat16`** (`(u+0x8000)>>16`, `mat.h:826-836`) has no NaN case: 131,070 NaN patterns become ±inf (65,534) or ±0 (65,536). | 0x7fff8000 → 0x8000 (−0); 0x7f807fff → 0x7f80 (inf); 0xffff8000 → 0x0000. | [E] | Appears new. The ties-away rounding itself is deliberate (PR 6925). Draft written. |
| D10 | **RVV build guard mismatch:** `ggml_vec_gelu_quick_f32` and `geglu_quick_f32` are guarded by `__riscv_v_intrinsic` (`vec.cpp:572`, `:613`), but the helper they call is defined only under `__riscv_v` (`vec.h:1444`). | — | [R], no compile attempted | **Known class:** issues 22159 and 28986, open PR 31082. |
| D11 | **`ggml_fp32_to_ue4m3`:** 7,340,093 positive inputs differ from nearest-even with saturation. Every x ≥ 256 maps to 0x7E; subnormal and tie handling also differ. | 0x1.9ffffep+8 → 0x7e; nearest is 0x7d. | [E] | **Known:** a TODO in the source describes exactly this. |

By design (documented or deliberate), recorded for completeness:
- The AVX512-BF16 body of the bf16 row converter flushes 16,711,678 subnormal inputs to zero; the source comment says so.
- ncnn fp32→fp16 flushes the fp16 subnormal range (184,549,374 inputs; maintainer's answer in issue 4962) and rounds ties away (30,720 inputs).
- Q8_0 rounding differs between architectures (table below).
- SIMD row bodies and their scalar tails give different bits for the same value, depending on its index in the row.
- SiLU, GELU-quick and GELU return ±0 where the exact value is a tiny nonzero: 2.6–3.0·10^6 inputs, inherent in the formulas.

## Per-kernel results

ulp means the binary32 ulp of the exact value. The reference is the glibc double routine (error below 2^-28 binary32 ulp); maximum points were re-evaluated with mpmath.

| kernel (llama.cpp unless noted) | spec | domain | result | max error | where | tag |
|---|---|---|---|---|---|---|
| fp16→fp32 portable (`ggml-impl.h:415-436`); also fills the `ggml_table_f32_f16` lookup table that x86 uses | exact | 2^16 | Exact, NaN payload included; sNaN quieted | 0 | — | [E+hw] (equals F16C) |
| same, with FTZ+DAZ set | exact | 2^16 | exact | 0 | — | [E] |
| fp32→fp16 portable (`ggml-impl.h:438-462`) | RNE; ±0, subnormals, inf, NaN | 2^32 | RNE on all non-NaN inputs; NaN → sign\|0x7e00 (payload dropped) | 0 | — | [E+hw]; numpy agrees |
| same, with FTZ+DAZ set | RNE | 2^32 | identical | 0 | — | [E] |
| same, on x87 | RNE | 2^32 | wrong for 1.83·10^9 inputs (D2) | — | [65520, 2^126) | [E] |
| s390 `__lzs_f32cx4_to_f16` (`simd-mappings.h:1247-1263`) | RNE | 2^32 | RNE; NaN → 0x7e00 | 0 | — | [E] |
| F16C `vcvtps2ph` / `vcvtph2ps` | RNE | 2^32 / 2^16 | RNE; NaN payload kept | 0 | — | hardware vs my integer reference |
| NEON `__fp16`, POWER9 `xscvdphp`, RISC-V zfh/zvfh, LoongArch `xvfcvt` | IEEE | — | IEEE by ISA spec; differ only in NaN policy (table below) | — | — | [R] |
| fp32→bf16 `ggml_compute_fp32_to_bf16` | RNE, quiet NaN | 2^32 | RNE; NaN → (u>>16)\|0x40 | 0 | — | [E] |
| fp32→bf16, AVX512-BF16 body of `ggml_fp32_to_bf16_row` | documented flush to zero | 2^32 | RNE except 16,711,678 subnormals → ±0 | — | — | [E+hw] |
| bf16→fp32 (scalar, AVX2 and AVX-512 shifts) | exact | 2^16 | exact | 0 | — | [E] |
| `ggml_v_expf`: NEON = SVE = AVX2 = SSE2+FMA = VXE = RVV | exp | 2^32 | Bit-identical to each other. Overflow from 0x1.62e43p+6 and zero from −0x1.9fe36ap+6, the same thresholds as correct rounding | **1.953580 ulp** (normal range); 1.288 ulp (subnormal) | x = −5.19868708 | [E+hw for AVX2] |
| `ggml_v_expf`, SSE2 without FMA | exp | 2^32 | thresholds exact | 1.993498 ulp | x = 16.2887 | [E] |
| `ggml_v_expf`, AVX-512 (scalef) | exp | 2^32 | thresholds exact | **2.237783 ulp** (D4) | x = −4.5553937 | [E+hw] |
| `exp_ps_sve` (FEXPA) | exp | 2^32 | NaN at ±inf and \|x\| ≳ 2.36e38 | **65.42 ulp** (D5) | x = −84.565 | [E] |
| glibc `expf` (scalar tails, log-softmax) | exp | 2^32 | — | 0.501637 ulp | x = −0.0070556 | [E] (this libm only) |
| exp on the softmax domain (x ≤ 0) | exp | 2^31 | — | FMA family 1.953580; AVX-512 2.237783; SSE2 no FMA 1.972694; FEXPA 65.42; glibc 0.5016 ulp | — | [E] |
| SiLU, vector FMA family (`x/(1+v_expf(−x))`) | x/(1+e^−x) | 2^32 | NaN at −inf. Returns −0 for x < −88.72, although the exact value is a normal float down to about −92 (2,613,244 inputs, every variant) | 4.014701 ulp for x ≥ −87 | x = −16.774 | [E] |
| SiLU, vector AVX-512 / SSE2 without FMA | same | 2^32 | as above | 4.094078 / 4.032424 ulp | x ≈ −16.8 | [E] |
| SiLU, scalar `ggml_silu_f32` (tails) | same | 2^32 | as above | 2.375642 ulp | x = −16.709 | [E] |
| GELU-quick: vector FMA family / AVX-512 / SSE2 without FMA / scalar | x/(1+e^{−1.702x}) with the float constant | 2^32 | NaN at −inf; 2,988,120 inputs → ±0 | 66.49 / 66.02 / 66.49 / 65.33 ulp for x ≥ −51. Caused by rounding 1.702·x (condition number ≈ 73), not by the kernel | x ≈ −42.9 | [E] |
| GELU scalar `ggml_gelu_f32` (bf16 path) | tanh form | 2^32 | Cancellation in `1+tanhf` for x < 0; relative accuracy fully lost below about −5.5 | 204.79 ulp for x ≥ −3 | x = −2.998 | [E] |
| GELU f32 through the fp16 table (`GGML_GELU_FP16` is defined) | tanh form | 2^32 | fp16 approximation by design | 0.003906 absolute; 0.4034% relative (where \|gelu\| ≥ 1e-3) | x = 9.0039; x = −3.367 | [E] |
| GELU / GELU-quick fp16 tables | correctly rounded fp16 | 2^16 | 273 / 0 finite entries off by 1–2 fp16 ulp; −inf entry is NaN (D8); about 1,800 entries per table are libm-fragile | 2 fp16 ulp | x = −4.72656 | [E] (glibc only) |
| softplus op | log(1+e^x) | 2^32 | — | 1.541 ulp | x = −1.2656 | [E] |
| `nearest_int` (x + 12582912.f) | RNE to integer | 2^32 | Equals `rintf` on all 2,499,805,178 inputs with \|x\| ≤ 4194303 (its asserted domain); garbage outside (4194304 → −4194304, inf → −4194304, NaN → 0) | 0 in domain | — | [E] |
| Q8_0/Q8_1 element quantiser, 9 variants, at x = ±amax | \|q\| ≤ 127 | all 2^31 positive finite amax | Exactly ±127 whenever id is finite and nonzero (WASM: ±126/127). **For non-degenerate blocks, −128 is never emitted.** Degenerate blocks: D6 | — | — | [E] |
| Q8_K endpoints (reference, RVV, WASM) | \|q\| ≤ 127 | all 2^32 signed extremes | ±127 for every finite iscale. The reference never emits −128; RVV and WASM only for \|m\| < 3.73e-37 | — | — | [E] |
| FP8 E4M3 encoder | OCP, RNE, saturating | 2^32 | exact | 0 | — | [E] |
| UE4M3 encoder | RNE, saturating | 2^31 | D11 (known TODO) | — | — | [E] |
| XNNPACK `fp16_ieee_from_fp32_value` | RNE | 2^32 | Same algorithm as ggml's portable path (compared line by line): RNE with SSE math; D2 under x87 | 0 | — | [R] + [E] of the ggml replica |
| XNNPACK `math_cvt_bf16_fp32` | RNE, NaN kept | 2^32 | RNE; NaN → (u>>16)\|0x40 | 0 | — | [E] |
| ncnn `float32_to_float16` | IEEE RNE | 2^32 | Ties away (30,720 inputs); fp16 subnormal range flushed (184,549,374); NaN → sign\|0x7e00 | — | — | [E] |
| ncnn `float16_to_float32` | exact | 2^16 | exact; sNaN not quieted | 0 | — | [E] |
| ncnn `float32_to_bfloat16` | round half away (intended) | 2^32 | 32,640 ties differ from RNE as intended; D9 for NaN | — | — | [E] |

## Cross-architecture agreement

**expf**: inputs with different bits, over all 2^32 ([E]; any NaN counts as equal to any NaN).

| | NEON / SVE / AVX2 / SSE2+FMA / VXE / RVV | SSE2 no FMA | AVX-512 | SVE FEXPA | glibc expf |
|---|---|---|---|---|---|
| NEON family | 0 | 1,901,924 | 87,227,468 | 337,449,969 | 111,764,400 |
| SSE2 no FMA | | 0 | 87,369,228 | 337,441,147 | 111,716,442 |
| AVX-512 | | | 0 | 343,234,133 | 144,495,449 |
| SVE FEXPA | | | | 0 | 324,720,327 |

The six FMA-based variants are bit-identical on every input. An AVX-512 build gives different softmax and SiLU bits from AVX2 or Arm builds on about 2% of inputs. Every SIMD build disagrees with its own scalar tail on about 2.6% of inputs.

**SiLU and GELU-quick**: inputs with different bits, over all 2^32 ([E]).

| pair | SiLU | GELU-quick |
|---|---|---|
| FMA family vs AVX-512 | 38,537,622 | 38,558,570 |
| FMA family vs SSE2 without FMA | 830,375 | 837,907 |
| FMA family vs scalar tail (glibc) | 51,711,965 | 128,916,917 |
| AVX-512 vs scalar tail | 66,379,452 | 137,095,191 |

GELU-quick's scalar tail also uses a different formula, `x*(1/(1+e))` instead of `x/(1+e)`.

**Q8_0/Q8_1 activation quantiser**: share of elements whose code differs from the scalar reference `roundf(x·(1/(amax/127)))`, over 4·10^6 blocks of 32 ([S]).

| variant | rounding | reciprocal | Gaussian fp32 | inputs rounded to fp16 | inputs rounded to bf16 | blocks differing (bf16) |
|---|---|---|---|---|---|---|
| reference (scalar) | ties away | 1/(amax/127) | 0 | 0 | 0 | 0 |
| x86 AVX/AVX2 | ties to even | 127/amax | 2.2e-6 | 1.5e-4 | 1.3e-3 | 2.3% |
| ARM NEON, RISC-V RVV, POWER9 (if `vrfin`) | ties to even | 1/(amax/127) | 1.7e-6 | 8.2e-5 | 7.8e-4 | 0.63% |
| POWER9 (if `xvrspi`), s390 VXE (`vfisb` M5=1) | ties away | 1/(amax/127) | 0 | 0 | 0 | 0 |
| LoongArch LASX | ties to even | 127/amax | 2.2e-6 | 1.5e-4 | 1.3e-3 | 2.3% |
| WASM SIMD | **truncation (D1)** | 1/(amax/127) | 0.49 | 0.49 | 0.49 | 100% |

- **Fixed amax, exhaustive:** the ties-to-even paths differ from the reference exactly on the exact-tie inputs, 128–140 of about 2.1·10^9 values per amax.
- **POWER:** whether `vec_round` on `vector float` lowers to `vrfin` or `xvrspi` was not settled from the documentation, so both are listed.
- **Q8_K:** every path rounds ties to even. They agree on all non-degenerate blocks except the sign choice when |max| = |min| (the reference takes the first such element, RVV the minimum, WASM the maximum). The signs of d, qs and bsums flip together, so dequantised values are equal.

**NaN behaviour** (reported, not judged):

| path | fp32 NaN → fp16 | fp16 NaN → fp32 |
|---|---|---|
| ggml portable, s390 vector | sign\|0x7e00 (payload dropped) | sign\|quiet\|payload<<13 on x86 and Arm (the multiply quiets); canonical 0x7fc00000 on RISC-V without zfh |
| x86 F16C, Arm FCVT with FPCR.DN=0, POWER9 | sign\|0x7e00\|top 9 payload bits | sign\|quiet\|payload<<13 |
| Arm with FPCR.DN=1 | default NaN 0x7e00 | 0x7fc00000 |
| RISC-V zfh/zvfh | canonical 0x7e00 (sign lost) | canonical 0x7fc00000 |
| numpy 2.5.3 | payload kept, sNaN not quieted (8,388,606 patterns differ from F16C) | — |
| ncnn | sign\|0x7e00 | payload kept, sNaN not quieted |

## Upstream searches

GitHub search API and web search, using public project names only:
- **llama.cpp, issues and PRs:** "wasm trunc_sat", "wasm quantize truncation", "wasm q8_0 rounding", "expm1" (→ PR 23759), "exp_ps_sve" (→ PR 13882), "ggml_v_expf ulp" (→ PRs 7154, 7551), "x87 fp16", "FLT_EVAL_METHOD", "i386 fp16", "nearest_int assert" (→ 2982, 3010), "quantize_row_q8_0 round nearest even", "gelu nan infinity", "__riscv_v_intrinsic" (→ 22159, 28986, PR 31082).
- **Maratyszcza/FP16:** "x87", "overflow infinity".
- **ncnn:** "bfloat16 nan", "float16 subnormal" (→ 4962), "fp16 round even", "float32_to_float16 rounding"; PR 6925 found through the bf16 search.

## What was not covered

- No upstream code was built or run on any architecture. Non-x86 results are emulations of the documented semantics.
- Not verified from the documentation: the POWER `vec_round` lowering, and the exact NaN and out-of-range results of s390 `vec_signed` and LoongArch `xvftintrne`. These only matter for degenerate blocks.
- libm-dependent paths were evaluated with glibc 2.39 only: `expf`/`tanhf`/`erff` in scalar tails, the GELU tables, sigmoid, tanh, log-softmax, ELU. Other libms (macOS, MSVC, musl, Bionic) were not modelled.
- Reductions (softmax sums, `ggml_vec_cvar_f32`) differ in accumulation order by design and are not per-element functions, so they were not enumerated.
- Also not covered:
  - the GPU backends;
  - the KleidiAI, AMX and repack quantisers;
  - XNNPACK's SIMD f16 microkernels;
  - ONNX Runtime (not reachable) and MNN.
- The effect of D1 on real model outputs in a WASM build was not measured.

Rerun everything with `research/practical/float/run.sh`.
