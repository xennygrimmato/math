<!-- DRAFT for the owner to review. Not filed. Target: github.com/Tencent/ncnn issues. Minor. -->

# x86 float2int8: +inf and values >= 2^31 quantise to -127 (ARM gives 127); NaN gives -127 (ARM gives 0)

**Commit read:** `e8a008917ed6e477b14abf48ccb3a95fe6a778f6`.

## Where

`src/layer/x86/x86_usability.h`:
* `float2int8_sse` (334-357, 359-389), `float2int8_avx` (1195-1234) and `float2int8_avx512` (2067-2080) add ±0.5 and
  call `cvttps2dq`. It returns 0x80000000 ("integer indefinite") for any input >= 2^31, for +inf and for NaN. The
  following `packs` / `cvtsepi32_epi8` and the `max(-127)` turn that into **-127**.
* The scalar `float2int8` (190-196), `(int)round(v)`, has the same result on x86. The conversion is undefined in C, and
  `cvttsd2si` gives INT_MIN.

On ARM (`arm_usability.h` 7-13, 31-53), `vcvtaq_s32_f32` / `fcvtas` saturate, so the same inputs give **127**, and
NaN gives 0.

## Exhaustive comparison (all 2^32 floats; our own intrinsics code on x86, ARM modelled from the ISA manual)

* SSE path vs x86 scalar: 2 inputs differ, ±0.49999997 (0x3effffff). There `v + 0.5` rounds up to 1.0, so the SIMD
  path gives ±1 and `round()` gives 0.
* x86 (SIMD or scalar) vs ARM: 830,472,191 inputs differ. These are the 813,694,977 positive values in [2^31, +inf],
  which give -127 instead of 127, and the 16,777,214 NaNs, which give -127 instead of 0. No finite |v| < 2^31 differs
  except the two above.

Witness: `float2int8_sse(+inf)` = -127; `float2int8_sse(3e9f)` = -127. ARM: 127.

## Impact

Only for activations that have already overflowed (e.g. +inf from an fp16-storage layer) or that lie 1.7e7 times
beyond the calibration threshold. The sign of the saturated value flips on x86, and outputs differ between x86 and
ARM. In the dynamic-quant paths, a block of zeros gets scale 127/0 = inf and 0·inf = NaN. That gives codes of -127 on
x86 (`lstm_x86.cpp` 407-412, `gemm_int8.h` 1456 ff.), but the descale is 0 there, so the result is still exact.

## Suggested fix

Clamp in float before converting, e.g. `_v = _mm_min_ps(_mm_max_ps(_v, _mm_set1_ps(-127.f)), _mm_set1_ps(127.f))`
before the +0.5 (NaN then maps to the second operand of `max`). Or saturate after `cvttps` by comparing the input with
2^31.

## Searched

ncnn issues and PRs: `float2int8 inf`, `int8 inf`, `int8 nan`, `cvttps`, `quantize infinity`. Nothing relevant.
