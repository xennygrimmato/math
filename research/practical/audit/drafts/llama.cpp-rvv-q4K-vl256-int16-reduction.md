<!-- DRAFT for the owner to review. Not filed. Target: github.com/ggml-org/llama.cpp issues ("Eval bug" or "Misc. bug" template). -->

# ggml-cpu (RVV, VLEN >= 256): `ggml_vec_dot_q4_K_q8_K_vl256` sums 32 products in an int16 reduction, which overflows

**Component:** `ggml/src/ggml-cpu/arch/riscv/quants.c`, commit `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d`, lines 2034-2051 (function starts at line 1975; dispatcher at lines 2064-2079). The same code was already present before the 2024 move into `ggml-cpu`.

## What happens

For each 32-weight sub-block the kernel does the following:

```c
vint16m2_t qv_0 = __riscv_vwmul_vv_i16m2(q4_0, q8_0, vl);          // vl = 32, int8*int8 -> int16 (exact)
vint16m1_t vs_0 = __riscv_vredsum_vs_i16m2_i16m1(qv_0, vzero, vl); // SEW=16 reduction: wraps mod 2^16
sum_1 += __riscv_vmv_x_s_i16m1_i16(vs_0) * scales[2*j+0];
```

(The second reduction, `vs_1`, at line 2048 has the same problem.) `vredsum.vs` is not a widening instruction. The RVV spec defines the integer reductions as computed at SEW, so overflow wraps silently. Here q4 is in [0,15] and q8 is in [-127,127]. The 32-product sum can therefore reach 32*15*127 = 60960, almost twice the int16 limit.

The bound is tight. An SMT check (z3, bit-vector model of `vwmul` + SEW=16 `vredsum`) proves that the reduction is exact for every input when it sums at most 17 products. With 18 products it can be wrong (UNSAT at 17, SAT at 18). This holds both for q8 in [-127,127] and for q8 in [-128,127].

The other Q4_K paths widen correctly:

* the VLEN=128 asm path uses `vwmacc` (2 products per int16 lane) and then `vwredsum.vs` to int32;
* the xtheadvector path uses `th.vwredsum.vs`;
* the RVV repack kernel `ggml_gemv_q4_K_16x1_q8_K` splits the sub-block into two halves of 16 products. It carries the comment "This might overflow, so we accumulate in two steps".

## Minimal reproducer (valid llama.cpp-quantised data)

Take a Q4_K row of n = 4096 weights, all equal to 1.0. `quantize_row_q4_K_ref` gives q4 = 15 and scale 63 in every sub-block. Take a Q8_K activation row of n = 4096 values, all equal to 1.0. `quantize_row_q8_K_ref` gives q8 = -127 with d = -1/127.

| | result |
|---|---|
| float dot product | 4096.0 |
| exact integer dot of the quantised blocks (= `ggml_vec_dot_q4_K_q8_K_generic`) | 4097.46 |
| `_vl256` kernel (RVV semantics emulated) | **-307.58** |

All 128 sub-blocks wrap: -32*15*127 = -60960 becomes +4576 in int16.

Random-data tests do not catch this. `test-backend-ops` and `test-quantize-fns` use uniform random inputs. We swept Gaussian weights and activations (200 rows of 4096 each per setting). With zero-mean activations no sub-block wrapped. Wrapping starts once there is a large common-mode component:

| weights ~ N(mw,1) | activations ~ N(ma,1) | sub-blocks that wrap | max error / sum\|w_i a_i\| |
|---|---|---|---|
| 0 | 0 to 4 | 0 / 25600 | 0 |
| 0 | 8 | 25 / 25600 | 0.085 |
| 4 | 4 | 2 / 25600 | 0.018 |
| 4 | 8 | 3717 / 25600 | 0.48 |
| any | 1000 (near constant) | 26-98 % | 1.1-2.2 |

So typical zero-mean LLM hidden states are unlikely to trigger it. Inputs with a strong common mode do trigger it, with errors of the order of the result itself. Examples are near-constant activation blocks (padding, flat image regions in im2col'ed convolutions, embedding models) and rows of same-sign weights.

## Where it runs

* VLEN >= 512 (e.g. VLEN-1024 cores): `ggml_repack_get_optimal_repack_type` returns nothing for Q4_K at 512/1024 (`// TODO`). Every Q4_K matmul therefore goes through `_vl256`.
* VLEN = 256 (e.g. SpacemiT X60/K1): by default (`GGML_RV_ZVFH=ON`) Q4_K weights with `ne[1] % 16 == 0` are repacked to `q4_K_16x1` and avoid this kernel. `_vl256` is still used in four cases:
  * tensors with `ne[1] % 16 != 0`;
  * builds without zvfh;
  * runs with the repack buffer disabled;
  * any other direct `vec_dot` use of Q4_K.

## Suggested fix (no extra instructions)

Use the widening reduction, which returns an int32:

```c
vint32m1_t vzero32 = __riscv_vmv_v_x_i32m1(0, 1);
...
vint32m1_t vs_0 = __riscv_vwredsum_vs_i16m2_i32m1(qv_0, vzero32, vl);
sum_1 += __riscv_vmv_x_s_i32m1_i32(vs_0) * scales[2*j+0];
// same for vs_1
```

This replaces one reduction with another, so the instruction count is unchanged. An alternative is to dispatch VLEN >= 256 to a variant of the widening VLEN-128 sequence. We have not measured the speed of either on RISC-V hardware, since no RVV machine was available.

## How this was checked

We did not build or run llama.cpp itself. The defect was verified in three ways:

* a bit-precise z3 model of the kernel's integer sequence;
* a C replica of the kernel, with scalar emulation of `vwmul`/`vredsum` and transcriptions of `quantize_row_q4_K_ref` and `quantize_row_q8_K_ref`, compared against exact integer arithmetic;
* a Lean 4 check: 17 products fit, 18 do not, and the 32-product witness wraps to -4576.

A run of `test-backend-ops -o MUL_MAT -b CPU` with a constant-input case on a VLEN >= 256 machine should reproduce it.
