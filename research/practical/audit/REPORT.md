# Audit of integer arithmetic in LLM inference kernels (28 Nov 2026)

Written by the coordinating session from the auditing agent's final report. Nothing here was filed
upstream. No upstream code was built or run: verdicts come from reading the sources, bit-precise SMT
models (z3), our own C replicas, and a Lean file. No person has checked this report.

## Audited commits

| project | commit |
|---|---|
| llama.cpp | `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d` (2026-11-28) |
| bitnet.cpp | `0b341e582afbf9e1011f24744b554c96a3477eb5` |
| TensorFlow | `4dd81abae49f421871449437149143ea332afb60` |
| LiteRT | `bd88d60e64fc20e2fad1df1054b828c629329fa2` |
| gemmlowp | `16e8662c34917be0065110bfcd9cc27d30f52fdf` |
| XNNPACK | `4c8a38ea120c01b5970f9b86371c25f3695828c6` |
| CMSIS-NN | `8c66eb18f672647588ddb72c0185f94f4f895bea` |

## Findings

### F1. llama.cpp, RISC-V vector kernel for Q4_K: int16 reduction overflows (appears unreported)

- **Where.** `ggml_vec_dot_q4_K_q8_K_vl256`, `ggml/src/ggml-cpu/arch/riscv/quants.c`, lines 2039–2040 and
  2047–2048 at the commit above.
- **What.** Each 32-element sub-block is computed by `__riscv_vwmul_vv_i16m2` (int8 × int8 → int16, exact)
  followed by `__riscv_vredsum_vs_i16m2_i16m1`, a non-widening reduction that wraps modulo 2^16, and the
  result is read back as int16. Worst case 32·15·127 = 60960 > 32767.
- **Checks.** z3: the reduction is exact for at most 17 products (UNSAT at 17, SAT at 18). Lean
  (`lean/LaneBounds.lean`): 17 products fit, 18 can overflow, the 32-product witness wraps 60960 to −4576.
  The coordinating session had the file fetched a second time independently: the reduction lines are as
  quoted, and the 128-bit and xtheadvector variants of the same kernel use the widening `vwredsum`.
- **Witness with valid quantised inputs.** Weights all 1.0, activations all 1.0, n = 4096: exact result
  4097.46, emulated kernel −307.58 (all 128 sub-blocks wrap). Scalar emulation of the documented RVV
  semantics; not run on RISC-V hardware.
- **Reachability.** Gaussian weights with zero-mean activations: never. Activation mean about 8σ: about 0.1%
  of sub-blocks wrap. Weights and activations both offset: 15–98% wrap, errors of the order of the result.
  The effect on real model outputs is not measured.
- **When the kernel runs.** Every Q4_K matmul at VLEN ≥ 512; at VLEN 256 for tensors the repack path does
  not take (`ne[1] % 16 != 0`, builds without zvfh, repack disabled). Not affected: VLEN 128, the
  xtheadvector path, the RVV repack kernel.
- **Fix.** `__riscv_vwredsum_vs_i16m2_i32m1` with `__riscv_vmv_x_s_i32m1_i32`: same instruction count.
- **Novelty.** Searched llama.cpp issues and pull requests (riscv/RVV with q4_K, overflow, int16, 16-bit,
  reduction, vl256) and the file history back to September 2024: no report found.
- **Draft issue.** `drafts/llama.cpp-rvv-q4K-vl256-int16-reduction.md`.

### F2. llama.cpp RVV IQ4_NL and MXFP4: last block dropped for odd block counts (known, unfixed)

Loops `ib + 1 < nb` with no tail (lines 5501, 5556, 6492, 6547). Reported upstream as issue 29131 (closed as
stale); fix PR 30643 not merged. Draft comment in `drafts/`.

### F3. XNNPACK scalar `xnn_qs8_requantize_rndnu` casts before clamping (known)

Differs from the NEON kernel by up to 255 for scale ≥ 1 and |x·s| ≥ 2^31. Already reported (PR 11450, open).

### F4. TFLite/LiteRT and CMSIS-NN double rounding: int32 wrap in `x*(1<<left_shift)` (documented contract)

Outside TFLite's stated input contract; recorded for the compatibility table.

### F5. WASM relaxed-SIMD Q8_0: weight byte −128 gives a platform-dependent result (observation)

llama.cpp's quantisers never emit −128, and the code documents the assumption.

## Kernels proved safe

Bounds are z3 certificates that no int16 lane can leave its range, over the full byte range the format
allows for weights and activations in [−127, 127] (what every llama.cpp activation quantiser produces).
Full table with file lines: `logs/ggml_lane_table.md`.

| kernels | verdict |
|---|---|
| x86 AVX2/AVX/SSSE3: Q1_0, Q2_0, Q4_0, Q4_1, Q5_0, Q5_1, MXFP4/NVFP4, IQ2_*, IQ3_*, TQ1_0, TQ2_0, Q2_K…Q6_K | safe, margins ≥ 16765 |
| x86 Q8_0 (sign trick) | safe, range ±32512, margin 255 |
| x86 IQ4_NL / IQ4_XS | safe, range ±32258, margin 509 |
| x86 repack Q4_K gemv/gemm (16 products per lane) | safe, range ±30480, margin 2287 (also in Lean) |
| x86 repack Q2_K, Q4_0, IQ4_NL, MXFP4; AMX and VNNI paths | safe |
| ARM dotprod, i8mm, SVE; `vdotq` emulation | safe (exact int32) |
| ARM TQ1_0/TQ2_0 without dotprod; new no-dotprod repack Q4_0/Q8_0 | safe, margins ≥ 16511; 24639 / 255 |
| LoongArch LASX/LSX; POWER VSX; s390 Q3_K; llamafile tinyBLAS | safe, margins 255–509 |
| RVV: TQ2_0, IQ4_NL arithmetic, VLEN-128 asm K-quants, repack Q4_K/Q4_0/Q2_K | safe |
| **RVV `q4_K_vl256`** | **unsafe (F1), range ±60960** |
| bitnet.cpp TL1 / TL2, all shipped presets | safe, ≤ 16256 / ≤ 24384 |

Headroom that could be used for speed: the x86 repack Q4_K kernels could accumulate 17 products per lane
(they use 16); bitnet's generators are safe up to block size 256 (TL1) and 258 (TL2), against 192 shipped.

## Requantisation compatibility (int32 → int8, same real scale)

Proved identical by z3 over the whole domain: gemmlowp's doubling high multiply and CMSIS-NN's C version
(except at a = b = INT32_MIN, unreachable); CMSIS-NN's assembly and C versions; CMSIS-NN and TFLite single
rounding; TFLite and CMSIS-NN double rounding.

Share of inputs on which two behaviours disagree, scale in [1e-6, 1), x·s uniform in [−200, 200] (measured):

| pair | disagree |
|---|---|
| double vs single rounding | 10.6% |
| double rounding vs TFLite int64 path | 20.8% |
| double rounding vs XNNPACK rndnu | 10.9% |
| double rounding vs XNNPACK fp32 | 11.5% |
| single rounding vs int64 path | 15.8% |
| single rounding vs XNNPACK rndnu | 1.3% |
| single rounding vs XNNPACK fp32 | 2.3% |
| XNNPACK rndnu vs fp32 | 2.1% |

Maximum discrepancy 1 in this domain; 255 for scale ≥ 1 with |x·s| ≥ 2^31 (F3, F4). The bound "double and
single rounding differ by at most 1" is a z3 result for right shifts only (the scout's run); for left
shifts it rests on a hand argument and sampling, because the new z3 queries did not finish.

## Not audited

- Anything needing a build of upstream code (compiled kernels, upstream tests on RISC-V, real-model
  outputs): building downloaded code was denied in this session and awaits the owner's decision.
- No RISC-V, Arm, LoongArch, POWER or s390 hardware or emulator: those semantics are emulated from the
  documentation.
- ONNX Runtime (sources not reachable from here); TOSA, TVM QNN, TFLite Micro, XNNPACK x86 microkernels.
- Read only through a mechanical inventory of int16 operations, not line by line: RVV VLEN-512/1024
  kernels, IQ1_S/IQ1_M, AVX (non-AVX2) K-quants, SpacemiT IME, KleidiAI, AVX-512 repack other than Q4_K.

## Files

`smt/`, `rvv_q4k/q4k_rvv_replica.c`, `x86/primitives.c`, `lean/LaneBounds.lean`, `requant/`, `tools/`,
`logs/`, `drafts/`. The upstream source text that was read is not stored in this repository.
