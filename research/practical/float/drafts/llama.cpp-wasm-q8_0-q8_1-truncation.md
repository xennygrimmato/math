# DRAFT (not filed) — ggml-cpu WASM: `quantize_row_q8_0` / `quantize_row_q8_1` truncate instead of rounding

**Target:** ggml-org/llama.cpp, read at commit `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d`.

**Where:** `ggml/src/ggml-cpu/arch/wasm/quants.c`, `quantize_row_q8_0` (lines 41–85; the conversion is line 73) and
`quantize_row_q8_1` (lines 87–139; line 120):

```c
const v128_t v  = wasm_f32x4_mul(srcv[j], wasm_f32x4_splat(id));
const v128_t vi = wasm_i32x4_trunc_sat_f32x4(v);
```

`i32x4.trunc_sat_f32x4_s` rounds toward zero. The scalar reference (`quantize_row_q8_0_ref`, `ggml-quants.c:273-296`)
uses `roundf`, and every other SIMD path (x86 `_mm256_round_ps`, NEON `vcvtnq_s32_f32`, RVV `vfncvt` with RNE, POWER
`vec_round`, s390 `vfisb`, LoongArch `xvftintrne`) rounds to nearest. The WASM `quantize_row_q8_K` in the same file
already uses `wasm_f32x4_nearest` before `trunc_sat`.

**One-input witness.** A block of 32 floats whose largest magnitude is 127.0 (so `d = 1`, `id = 1` exactly) and which
contains 1.9: the reference stores 2, the WASM path stores 1. Dequantised: 1.0 instead of 1.9.

**Size of the effect** (our scalar model of the documented WASM semantics, not run in a WASM engine; 4·10^6 random
blocks of 32 Gaussian values):

| | reference / other SIMD paths | WASM |
|---|---|---|
| elements differing from the reference | — | 49% |
| mean \|q·d − x\| / d | 0.242 | 0.490 |
| mean error in the direction of x (toward zero is negative) | ≈ 0.000 | −0.490 |

So activation quantisation error doubles and becomes biased: every activation magnitude is shrunk by half a
quantisation step on average, which biases dot products with Q4_0/Q8_0/... weights toward zero. For a fixed block scale
the WASM path differs from the reference on 71–75 million of the ~2.1·10^9 fp32 values in [−amax, amax] (all values
checked exhaustively for amax ∈ {0.1, 1, 3, 127, 1000}).

**Suggested fix:** `wasm_i32x4_trunc_sat_f32x4(wasm_f32x4_nearest(v))` (ties to even, like x86/ARM), the same pattern as
`quantize_row_q8_K` in this file. If bit-exactness with the scalar reference matters, add ±0.5 with the sign of v
before truncating (ties away, like `roundf`).

**Searched before drafting:** llama.cpp issues and pull requests for "wasm trunc_sat", "wasm quantize truncation",
"wasm q8_0 rounding", plus a web search for the function and intrinsic names. Nothing found. The same code is present
in 2023 history (it predates the `arch/wasm` split).
