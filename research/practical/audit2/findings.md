# Audit 2: integer arithmetic in quantised inference kernels (28 Nov 2026)

Written by the coordinating session from the auditing agent's final report. Nothing was filed upstream.
No upstream code was built or run, and nothing ran on hardware or QEMU: RVV and SIMD behaviour is our own
emulation of the documented semantics. No person has checked this report. The coordinating session
fetched the two files again independently and confirmed the quoted lines for N1, N2 and N4 and the
dispatcher defaults.

## Commits read

- llama.cpp `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d`. Line by line: `ggml/src/ggml-cpu/arch/riscv/quants.c`
  (all dot kernels and q8 quantisers), SpacemiT `ime1_kernels.cpp`/`ime2_kernels.cpp` (integer parts),
  `kleidiai.cpp` (glue only), x86 IQ1_S/IQ1_M and AVX (non-AVX2) K-quant paths, `arch/wasm/quants.c`,
  `tests/test-quantize-fns.cpp`. By scan only: `riscv/repack.cpp`, x86 `repack.cpp`.
- ncnn `e8a008917ed6e477b14abf48ccb3a95fe6a778f6` (2026-11-26): `x86/convolution_3x3_winograd_int8.h`,
  `x86/convolution_x86.cpp`, `quantize.cpp`, `option.cpp`; arm, riscv, mips, loongarch Winograd int8 headers
  grepped for the same division by 576.
- RVV intrinsic specification (riscv-non-isa/rvv-intrinsic-doc, main, not pinned): unsuffixed intrinsics are
  tail-agnostic, `_m` intrinsics tail- and mask-agnostic; agnostic elements are indeterminate.

## Findings

### N1. llama.cpp `ggml_vec_dot_iq3_xxs_q8_K_vl1024`: wrong result (new)

- `riscv/quants.c:5447`: `v_accum = __riscv_vslidedown_vx_i16m4(v_accum, 32, 32);` inside the loop over the
  8 sub-blocks. With vl = 32, elements 32..255 of the result are tail; the next iteration slides that tail.
- No legal tail policy gives the right answer: undisturbed tail makes sub-blocks 2..7 read sub-block 1;
  an all-ones tail makes them read 32 × (−1).
- Runs for every VLEN ≥ 1024 (dispatcher default, line 5469). Introduced by `3c7450cee` (PR 22754, 2026-06-04).
- Evidence: `replicas/rvv_vl1024_iq.py`. As written, 200/200 random blocks differ from the generic kernel;
  with a non-cumulative slide, 200/200 agree.
- Witness: activations non-zero only in elements 64..95. All-zero IQ3_XXS block, q8 = 1 there: reference
  integer sum 128, kernel 0 (undisturbed tail) or −192 (all-ones tail).
- Fix: `__riscv_vslidedown_vx_i16m4(v_accum, 32, 256)`.

### N2. llama.cpp `ggml_vec_dot_iq2_s_q8_K_vl1024`: wrong result (new)

- `riscv/quants.c:4189`: `__riscv_vmerge_vvm_u8m1(v_lo_g, v_hi_g, m_even, 16)` selects the second operand
  where the mask is set, so the first 16 elements of each 32-element sub-block get the high scale nibble.
  The quantiser (`ggml-quants.c:5398-5401`) and the generic kernel use the low nibble there.
- Runs for every VLEN other than 128, 256, 512 (dispatcher default, line 4225).
- Evidence: as written, 200/200 random blocks differ from the generic kernel; operands swapped, 200/200 agree.
- Witness: `scales[0] = 0xF0`, q8 = 1 on elements 0..15: reference 128, kernel 3968.
- Fix: swap the operands: `__riscv_vmerge_vvm_u8m1(v_hi_g, v_lo_g, m_even, 16)`.

### N3. llama.cpp RVV VLEN-512/1024 kernels read agnostic elements (new, latent)

- Q3_K and Q6_K, vl512 and vl1024 (lines 1462-1470, 1580-1588, 2593-2601, 2693-2701): unmasked `vwmacc`
  with vl = 16 on a 32-element accumulator, then a masked `_m` `vwmacc` with vl = 32. The second operation
  accumulates into the first one's tail and leaves elements 0..15 mask-agnostic.
- IQ1_M vl512 and vl1024 (lines 3528-3566, 3666-3703): same pattern with vl = 16/32/48 on 64 elements.
- IQ2_XXS vl512 (line 4769, used for every VLEN ≥ 512): `dot_all = vslidedown(dot_all, j*32, 32)` slides by
  cumulative offsets; correct only if the tail keeps the unslid data and the slide is done in place.
- Evidence: replica sections C and D. Exact when agnostic elements are left undisturbed (QEMU's default);
  wrong when they are written with ones, which the specification allows (Q6_K vl512: 320456 instead of
  300108; IQ2_XXS: −32 for blocks 2..7). How real VLEN-512/1024 cores behave is not known to us.
- Fix: `_tu` / `_tumu` policy variants; for IQ2_XXS reduce a temporary instead of assigning the slide back.
- `tools/rvv_policy_scan.py` flags accumulators updated with different vl or `_m` intrinsics: 20 in
  `riscv/quants.c` (exactly these), none in `riscv/repack.cpp`.

### N4. ncnn int8 Winograd F(4,3): int32 overflow from 26 input channels (new)

- x86 header: kernel transform 4444-4506, output transform 5184-6130, division by 576 at 5318-5323,
  5538-5543, 5793-5798. Same scheme in the arm, riscv, mips, loongarch headers (grepped only).
- The output transform holds X = 576·t in int32, t the exact convolution sum; it wraps once
  |t| > 2^31/576 = 3,728,270. `float2int8` clamps to [−127,127], so |t| can reach 145,161 × inch: reachable
  from 26 input channels. Winograd43 is chosen for every 3×3 stride-1 int8 convolution with inch > 8 or
  outch > 8 (`convolution_x86.cpp:958-965`) and is on by default (`option.cpp:70`).
- int16 intermediates are safe: |U| ≤ 18,288, |V| ≤ 12,700 (exact maxima of the linear forms).
- Evidence: exact integer replica `replicas/ncnn_wino43_int8.py` (matches direct convolution on 300/300
  random tiles). Witness: inch = 26, all inputs and weights 127: direct 3,774,186, Winograd43 −3,682,354.
- Reachability (estimate, not measured on models): zero-mean weights stay 10–30 times below the limit;
  positive activations with mostly positive filters (both mean about 63) cross it near 128 channels.
- Side note: the SIMD float division by 576 is off by one in 1.56% of values with
  1,864,137 ≤ |t| ≤ 2,097,149 (116,508 values; range corrected in audit 3; exhaustive over all 7,456,541 non-wrapping t); the scalar tail is exact.
- Fix: do not use Winograd43 for `num_input >= 26` (Winograd23 has headroom 2^31/4), or widen.

### Searches for prior reports (none found)

llama.cpp issues and PRs: `riscv OR rvv` (first page by update), `vl1024 OR vl512 OR "VLEN 1024"`, riscv/rvv
with `iq3_xxs`, `iq2_s`, `iq2_xxs`, `"tail agnostic" OR "mask agnostic" OR vslidedown OR vmerge`; PR 22754 and
closed PR 25397 read. ncnn: `winograd int8 overflow`, `winograd43 int8`, `int8 winograd wrong/mismatch/
accuracy/precision`; PR 1354 (2019, older implementation) read. All N1–N3 lines date from `3c7450cee`.

## Observations

- O1. `test-quantize-fns` runs vec_dot only for types with a CPU `from_float`; the IQ types have none,
  which is why the tests named in PR 22754 did not catch N1–N3.
- O2. Audit-1 F1 is more reachable than first reported: VLEN-1024 hardware exists (SpacemiT X100, per
  PR 25397), and there every Q4_K matmul goes through the overflowing `_vl256` kernel.
- O3. Several RVV IQ vl512/1024 kernels sum integer partial sums in `float` (can exceed 2^24): negligible.
- O4. The KleidiAI glue requantises Q8_0 and Q6_K weights to per-row int8: lossy by design, not quantified.
- O5. SpacemiT IME1 activation quantiser on an all-zero row computes 1/0 → NaN → 127, times scale 0:
  harmless. The custom `vmadot*` instructions were taken from mnemonics only.
- Audit-1 F1, F2, F5 are still present at this commit.

## Kernels proved safe (z3: no int16 lane leaves its range)

Domain: weights over every byte the format allows; activations in [−127,127], as produced by every llama.cpp
q8 quantiser including RVV `quantize_row_q8_K` (`riscv/quants.c:122-216`). Script `smt/lane_table2.py`,
table `logs/lane_table2.md`.

| kernels | max abs lane | margin |
|---|---|---|
| RVV Q4_K vl128 asm; mins bsum pairs | 3810 / 4064 | 28957 / 28703 |
| RVV Q3_K vl256/512/1024, Q6_K vl512/1024 | 508 / 4064 | 32259 / 28703 |
| RVV IQ1_S, IQ1_M, all VLEN | 127 | 32640 |
| RVV IQ2_S/XS/XXS, IQ3_S, IQ3_XXS, IQ4_XS, all VLEN | ≤ 16129 | ≥ 16638 |
| RVV TQ1_0, Q1_0, q8_K bsums | ≤ 4064 | ≥ 28703 |
| x86 IQ1_S/IQ1_M (AVX2 and AVX) | 254 | 32513 |
| x86 repack q8_K_4x8 bsums / IQ4_NL `mul_sum_i8_pairs` | 2032 / 32258 | 30735 / 509 |
| WASM relaxed dot (Q6_K, Q5_*, Q4_*, Q3_K/Q2_K, Q8_0 with x ≠ −128), assuming a saturating pmaddubsw lowering | ≤ 32258 | ≥ 509 |
| ncnn Winograd43 int16 transforms | 18288 (U), 12700 (V) | 14479, 20067 |

Lane safety says nothing about N1–N3, which are indexing and policy errors, not overflows.
Read only, no new certificate: x86 AVX (non-AVX2) Q2_K..Q6_K; x86 AVX-512 repack Q4_K/Q2_K int16 chains
(inventory of `add_epi16` expressions, not full dataflow).

## Not done

- Nothing on hardware or QEMU; behaviour of agnostic elements on real VLEN-512/1024 cores unknown.
- Replicas exist only for IQ3_XXS vl1024 and IQ2_S vl1024; the other RVV IQ kernels were read only.
- `riscv/repack.cpp` scanned only; SpacemiT custom instructions not modelled; KleidiAI library kernels not read;
  x86 IQ1_M scale shuffle not replicated.
- ncnn: `gemm_int8`, packed and im2col int8 convolutions, innerproduct, LSTM int8, Vulkan int8 shaders not read;
  Winograd23 not certified; non-x86 Winograd int8 only grepped.
- Not started: MNN, ExecuTorch, whisper.cpp, tract, candle.

## Files

`drafts/` (two draft issue texts, not filed), `replicas/`, `smt/lane_table2.py`, `tools/rvv_policy_scan.py`,
`logs/`. The replicas read upstream lookup tables at run time from a local copy of `ggml-common.h` that is
not stored here.
