# Audit 3: ncnn int8 kernels, MNN, llama.cpp WASM (29 Nov 2026)

Saved by the coordinating session from the auditing agent's final report, unchanged below this paragraph. The coordinating session re-fetched the MNN assembly file and confirmed the instructions quoted for M1. Nothing was filed. No person has checked this report.

This round found one new real bug, in MNN's ARM int8 GEMM for CPUs without the dotprod instructions. It also confirmed by reading that audit 2's ncnn Winograd F(4,3) overflow (N4) is present on all five CPU architectures, and found one minor ncnn quantiser issue. Every other int8 kernel in scope is safe, as is the WASM SIMD code, which has no new discrepancy.

No upstream code was built or run, and nothing was filed or posted anywhere. The only compiled code is my own intrinsics replica of ncnn's x86 quantiser. Non-x86 behaviour is modelled from the ISA documentation, not run on hardware. Everything is under `research/practical/audit3/`.

## Commits read
| project | commit | what |
|---|---|---|
| ncnn | `e8a008917ed6e477b14abf48ccb3a95fe6a778f6` (2026-11-26) | `src/layer/{x86,arm,riscv,mips,loongarch}`: all `*int8*.h` (gemm_int8, gemm_wq_int8, packed and im2col int8 convolution, depthwise int8, Winograd int8, lstm/gru/rnn int8), the five `*_usability.h` quantisers, innerproduct and depthwise .cpp, `option.cpp`, `quantize.cpp` |
| MNN | `73d5297bc3cfa9ad274488aec25e6cb1acc7d474` (2026-11-27) | CPU backend: arm64/arm32 int8 asm, x86 sse/avx/avx512 GemmInt8, RVV int8, `ConvInt8TiledExecutor.cpp`, `Int8FunctionsOpt.cpp`, `CommonOptFunction.cpp` (dynamic quantisation), `ConvolutionFloatFactory.cpp`, `CPUTFQuantizedConv2D.cpp`; `schema/default/CaffeOp.fbs`; converter `WeightQuantAndCoding.cpp`; `IDSTEncoder.hpp`; `tools/quantization`; `llmexport` quantiser; in-repo `skills/cpu/*.md` docs |
| llama.cpp | `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d` (fresh copy) | `arch/wasm/quants.c` line by line; wasm branches in `simd-mappings.h` and `ggml-cpu.c` |

The int16-accumulation question was answered on every path with `tools/int16_chain_scan.py`. It counts int8×int8 products per 16-bit lane before widening, for NEON intrinsics, AArch64 asm, ARMv7 asm, RVV, LoongArch and MIPS. Every hit with more than 2 products, and every flag, was then read by hand.

## Findings

### M1 (new, medium). MNN ARM int8 GEMM without dotprod: int16 lane wraps when weights and activations are both −128
- **Where:** `arm/arm64/MNNGemmInt8AddBiasScale_16x4_Unit.S` lines 155-171 and 216-234; `arm32/` has the same scheme.
  - `smull v8.8h,v0.8b,v4.8b` then `smlal2 v8.8h,v0.16b,v4.16b` puts w[i]·a[i] + w[i+8]·a[i+8] in one int16 lane before `sadalp`.
  - (−128)·(−128)·2 = 32768 wraps to −32768.
  - MNN's own C reference (`Int8FunctionsOpt.cpp` 1568-1615) sums in int32, so it does not wrap.
- **Why −128 occurs on both sides:**
  - 8-bit asymmetric weights use clampMin = −128 (`WeightQuantAndCoding.cpp` 164-167, `IDSTEncoder.hpp` 113/313; also `llmexport`, which is asymmetric by default with `--quant_bit 8`). Every block minimum encodes to −128.
  - Dynamic asymmetric activations are clamped to [−128, 127], with the row minimum, or the zeros after a ReLU, mapping to −128 (`CommonOptFunction.cpp` 417-462 and 584-590). This quantiser runs on every decode step (`ConvInt8TiledExecutor.cpp` 2413).
- **When it runs:**
  - ARMv7, and ARMv8 cores without dotprod such as A53/A72/A73 (Raspberry Pi 3/4); the kernel is replaced only under `supportSDot` (`Int8FunctionsOpt.cpp` 2683/2718).
  - With `Memory_Low` and quantised weights, which always create the dynamic int8 executor whether or not sdot is present (`ConvolutionFloatFactory.cpp` 143-154).
- **Witness:** K = 16, float weights `[-1]*15+[1]`, ReLU activations `[0]*15+[1]`. Both quantise to `[-128]*15+[127]`. The exact integer dot is 261,889; the kernel gives −196,863 (7 lanes wrap). The float output is wrong by −14.11 where the true output is 1.0.
  - I traced one lane by hand against the documented SMLAL2 semantics: it is modular, and only SQDMLAL saturates.
- **How often (replica, K = 4096):**
  - Gaussian float weights: 0 of 2000 dot products wrong. The block minimum is essentially unique, so ordinary FP checkpoints are probably unaffected.
  - Ternary weights with ReLU activations: 500/500 wrong. Ternary weights with SiLU activations: 376/500. Weights on a 4-bit grid with ReLU: 440/500. Weights clipped at −2 with ReLU: 499/2000.
  - So the trigger is weights already on a grid (QAT, ternary, re-exported low-bit checkpoints) combined with activations that have a flat minimum. Not measured on real models.
- **z3:** for operands in [−128, 127], the only possible overflow is all four bytes equal to −128. With one operand kept ≥ −127 the lane is safe, margin 255.
- **Fix:** keep one operand ≥ −127 for this kernel. MNN already does exactly this in `CPUTFQuantizedConv2D.cpp` 234-237 (`if (dstX[0] == -128) dstX[0] = -127;`). The alternative is to widen after every product.
- **Prior reports:** issue #343 (2019) asked about exactly these instructions. It was answered "127·127·2 = 32258 < 32767" and closed, before asymmetric weights and dynamic quantisation existed. So the problem is new, but the issue text should cite #343. #5191 is unrelated (sdot/i8mm machines).
- **Evidence:** reading, replica on random inputs, z3. Draft: `drafts/mnn-arm-nodotprod-int8-gemm-int16-wrap-asymmetric.md`.

### N4 update (audit 2 finding: ncnn int8 Winograd F(4,3), int32 overflow from 26 input channels) — confirmed by reading on all five architectures, with refinements
- **Confirmed by reading:** arm, riscv, mips and loongarch all have the same kernel transform matrix in int16, the ×4 compensation on row 5, and a final division by 576 (line table in the addendum draft). RISC-V does the scalar tail in `unsigned int`, so its wrap is defined behaviour.
- **ARM selection differs from x86:** ARM requires inch ≥ 8 and outch ≥ 8, and disables int8 Winograd entirely when the CPU has dotprod (`convolution_arm.cpp` 1263-1268). On ARM, N4 therefore affects only ARMv7 and ARMv8.0 cores.
- **Division by 576, exhaustive over all 7,456,541 non-wrapping t:**
  - The truncating SIMD paths (x86, arm, riscv, loongarch) are off by one for 116,508 values, with |t| in 1,864,137..2,097,149. Audit 2's stated range is corrected to this.
  - MIPS (`__msa_ftint_s_w`, which rounds to nearest by default) is exact for every value. So converting with round-to-nearest fixes the division completely; it does not fix the overflow.
- Draft: `drafts/ncnn-int8-winograd43-addendum.md`.

### Winograd F(2,3) int8 (ncnn): certified, contract limit only
- int16 bounds |U| ≤ 1143 and |V| ≤ 508. The output X = 4t is exact in wrapping int32 for inch ≤ 3698.
- Witness at inch = 3699, all inputs and weights 127: direct 536,950,539, Winograd23 −536,791,285. The direct int8 path wraps only from inch = 14,794.
- It runs only if the user turns `use_winograd43_convolution` off.
- Evidence: exact replica (2000/2000 random tiles equal to direct convolution); x86 transforms read, SIMD and scalar.

### Q1 (new, minor). ncnn x86 quantiser maps +inf and values ≥ 2^31 to −127 (ARM: 127), and NaN to −127 (ARM: 0)
- Cause: `cvttps2dq` returns INT_MIN for these inputs, and the clamp then gives −127; this holds for the SSE, AVX and AVX-512 helpers and for the scalar `(int)round`. ARM's conversion saturates instead.
- Exhaustive over all 2^32 floats: 830,472,191 inputs differ between x86 and ARM. Only ±0.49999997 differ between SSE and scalar (+0.5 double rounding gives ±1).
- In the dynamic-quant paths, all-zero rows hit 0·inf = NaN and get codes of −127, but the descale is 0, so the result is exact.
- Evidence: exhaustive run of my replica on this x86 CPU. Draft: `drafts/ncnn-x86-float2int8-inf-sign.md`. No prior report found.

### Documented contracts (not findings)
- MNN `Int8GemmKernelFast`:
  - x86 relies on `nbits() <= 7`. z3: a 7-bit weight pair is safe (margin 128); a full 8-bit pair saturates `maddubs` (e.g. 250·35 + 192·126 = 32942).
  - ARM FAST keeps the whole K loop in int16 (2·src_depth_quad products per lane) and relies on `OVERFLOW_AWARE`, which only the express API `_Conv(..., accumulateToInt16)` sets.
  - Both conditions are documented in MNN's own `skills/cpu/kernel/arch/{x86_64,arm}.md`.
- WASM: D1 (Q8_0/Q8_1 truncate instead of rounding) and audit-1 F5 (relaxed Q8_0 with weight −128) are unchanged.

## Kernels proved safe
z3 table in `logs/lane_table3.md`. For ncnn, the activation domain [−127, 127] is guaranteed because every `float2int8` variant clamps there (x86, arm, riscv, loongarch, mips usability headers).

| kernel | products per int16 lane | domain | max \|lane\| | margin |
|---|---|---|---|---|
| ncnn ARM gemm / im2col / packed conv, lstm/gru/rnn, innerproduct (all no-dotprod and ARMv7 paths) | ≤ 2 (no chain crosses a loop or label) | ±127 × ±127 | 32258 | 509 |
| ncnn LoongArch `vmulwev`+`vmaddwod`; MIPS `dotp_s_h` | 2 | ±127 | 32258 | 509 |
| ncnn single products (`vmull_s8`→`vaddw`, `mullo_epi16`, RVV `vwmul`, `vmul_h`, `mulv_h`); depthwise | 1 | ±127 | 16129 | 16638 |
| ncnn x86 `madd`/`dpwssd`/`dpbssd`; VNNI `dpbusd` with B+127 (needs B ≠ −128, which the quantisers guarantee) | int32 only | — | — | — |
| ncnn Winograd23 int16 U, V | — | ±127 | 1143 / 508 | 31624 / 32259 |
| MNN ARM `w4` kernels (int4 weights [0,15]) | 2 | [0,15] × [−128,127] | 3840 | 28928 |
| MNN TF-quantised conv (weight −128 rewritten to −127) | 2 | [−127,127] × [−128,127] | 32512 | 255 |
| MNN AVX-512 no-VNNI (alternate bytes zeroed) | 1 | u8 × s8 | 32640 | 128 |
| MNN AVX2 / AVX-512 7-bit Fast kernels | 2 | u8 × [−64,63] | 32640 | 128 |
| MNN AVX2/SSE `w4` | 2 | u8 × [0,15] | 7650 | 25117 |
| MNN SSE/AVX2 normal kernels (int16 `madd`); AVX-512 VNNI | exact | — | — | — |
| MNN RVV (`vwmul` then `vwredsum`) | 1 | ±128 | 16384 | 16383 |
| llama.cpp WASM Q3_K / Q6_K `i16x8_mul` sites | 1 (×scale) | — | 16384 / 4096 | ≥ 16383 |
| llama.cpp WASM: all other paths (`dot_i16x8`; relaxed dot with the 7-bit operand in [0,31] or \|x\|) | exact, or as in audit 2's lane table | — | — | — |

For WASM I also checked every kernel's layout, offsets, scale indexing and tails against the generic reference by hand: Q2_K, Q3_K relaxed and plain, Q4_0/1, Q5_0/1, Q4_K, Q5_K, Q6_K, Q8_0, and the Q8_K/Q8_1 sums. All match.

## Searches for prior reports
GitHub search, issues and PRs separately, public project names only; logs in `logs/search_*.log`.
- **MNN:** `int16 overflow`, `smlal`, `overflow int8 arm`, `dotprod int8 wrong`, `A53 int8`, `A72`, `Raspberry int8`, `MNNGemmInt8AddBiasScale_16x4_Unit`, `low memory armv8`. #343 and #5191 were read as web pages; the comment API is blocked in this session.
- **ncnn:** `float2int8 inf`, `int8 inf`, `int8 nan`, `cvttps`, `quantize infinity`, `winograd23 int8`, `winograd int8 576`, `int8 lstm zero`. Nothing relevant.

## Not done
- No hardware or emulator runs.
- MNN: the SME2, ARMv8.2/8.6 sdot/i8mm and low-bit (w2/w3) asm were not read; they use exact dot instructions or int4 operands. Also not read: the ARM depthwise int8 asm beyond the scanner, the KleidiAI and SpaceMiT paths, HQQ weight ranges, the `MNNDynamicQuantFP32_Pack4/8` asm, and the static int8 path for imported ONNX QDQ models (which could also carry −128 on both sides; not checked).
- ncnn: Vulkan int8 shaders; x86 VNNI-INT8 files only via the primitive inventory.
- Priority 4 not started: ExecuTorch, whisper.cpp, tract, candle.
- The effect of M1 and Q1 on real models was not measured.

## Files (all under `research/practical/audit3/`)
- `tools/int16_chain_scan.py`
- `smt/lane_table3.py`
- `replicas/`: `mnn_arm_nodot_int16_pair.py`, `ncnn_wino23_int8.py`, `ncnn_wino43_div576_modes.py`, `ncnn_float2int8_x86.c`
- `logs/`
- `drafts/`: three drafts, none filed

Upstream sources are in the scratchpad (`a3src/`, 64 MB), not in the repo.
