# DRAFT (not filed) — portable fp32→fp16 gives NaN or wrong finite values instead of inf under x87 excess precision

**Target:** ggml-org/llama.cpp at `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d`, `ggml/src/ggml-impl.h:438-462`
(`ggml_compute_fp32_to_fp16`, used by `GGML_FP32_TO_FP16` everywhere outside ggml-cpu, e.g. block scales written by
`quantize_row_*_ref`, and by ggml-cpu when no hardware conversion is selected). The same algorithm is in
Maratyszcza/FP16 `fp16_ieee_from_fp32_value` and in XNNPACK `src/xnnpack/fp16.h` (4c8a38ea), so it could be raised
there instead.

**Mechanism.** The algorithm gets overflow to infinity from the binary32 multiply in

```c
float base = (fabsf(f) * scale_to_inf) * scale_to_zero;   // scale_to_inf = 0x1.0p+112f
```

With `FLT_EVAL_METHOD == 2` (x87 arithmetic: 32-bit x86 builds without `-mfpmath=sse`, i.e. gcc's default for `-m32`
before SSE2 math), the product is evaluated in extended precision, does not overflow, and `base` stays 4·|f|. The later
bit extraction then reads exponent/mantissa bits of `bias + 4|f|` and produces garbage.

**Witnesses** (our replica of the function compiled with `gcc -O2 -mfpmath=387` on x86-64, so `FLT_EVAL_METHOD == 2`;
identical over all 2^32 inputs to a separate long-double model; both C standard and GNU excess-precision modes):

| f | correct | x87 build |
|---|---|---|
| 65504 | 0x7bff | 0x7bff |
| 65520 | 0x7c00 (inf) | 0x7c00 |
| 100000 | 0x7c00 | **0x7e1a (NaN)** |
| 1e30 | 0x7c00 | **0x4a50 (= 12.625)** |

All finite |f| in [0x1.002002p+16, 0x1.fffffep+125] are wrong: 1,828,646,904 of the 2^32 inputs. Everything else
(all other finite values, subnormals, ±0, ±inf, NaN) is still correct. With SSE math (every x86-64 build) the
function is exactly RNE on all 2^32 inputs.

**Reachability.** Only builds with x87 floating point (32-bit x86 without SSE2 math, or MSVC `/arch:IA32`), and only for
values beyond the fp16 range. Low priority; relevant mostly because the outcome is a NaN or a plausible finite value
rather than inf.

**Possible fix.** Make the overflow explicit (e.g. `if (fabsf(f) >= 65520.0f) return sign | 0x7c00` for non-NaN), or
force the intermediate to binary32 (`volatile` or `-ffloat-store`, `-fexcess-precision=standard` is not enough for the
unassigned intermediate).

**Searched:** llama.cpp issues/PRs for "x87 fp16", "FLT_EVAL_METHOD", "i386 fp16"; Maratyszcza/FP16 for "x87" and
"overflow infinity". Nothing found.
