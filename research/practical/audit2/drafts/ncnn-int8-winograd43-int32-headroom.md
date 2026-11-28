<!-- DRAFT for the owner to review. Not filed. Target: github.com/Tencent/ncnn issues. -->

# int8 Winograd F(4,3) convolution: the 576-scaled int32 result wraps for valid int8 inputs once |conv| > 3,728,270 (from 26 input channels)

**Where:** `src/layer/{x86,arm,riscv,mips,loongarch}/convolution_3x3_winograd_int8.h`, commit `e8a008917ed6e477b14abf48ccb3a95fe6a778f6`. Example (x86): kernel transform lines 4444-4506, output transform 5184-6130.

## What happens

The kernel transform uses the integer matrix 24·G, with row 5 scaled by 6 and compensated by ×4 in the output transform. The output transform therefore produces X = 576·t in int32, where t is the exact int8 convolution sum. It then divides by 576:

* scalar tail: `tmp0 / 576`;
* SIMD paths: `cvttps(cvtepi32_ps(X) * (1.0/576))`.

So the int32 range is used 576 times faster than in the im2col/packed int8 paths. X wraps as soon as |t| > 2^31/576 = 3,728,270.

With ncnn's own quantiser, activations and weights are in [-127,127] (`float2int8`, src/layer/quantize.cpp 30-36). The direct int32 sum can reach 9·127·127·inch = 145,161·inch, so the wrap is reachable from **inch = 26** upward. `create_pipeline_int8_x86` selects winograd43 for every 3x3 s1 int8 convolution with inch > 8 or outch > 8 when `use_winograd43_convolution` is on, which is the default (option.cpp line 70).

The int16 intermediates are fine:
* |U| ≤ 18,288 (kernel transform), margin 14,479;
* |V| ≤ 12,700 (input transform), margin 20,067.

Only the final int32 value overflows.

## Minimal witness (valid int8 data)

inch = 26, all input values 127 (a constant patch at the calibration maximum; KL calibration clamps to 127) and a 3x3 filter whose weights are all 127 (any all-equal positive filter after per-channel quantisation).

| | output |
|---|---|
| direct int8 convolution (int32) | 3,774,186 |
| winograd43 (scalar `/576` and SIMD float path) | **-3,682,354** |

With inch = 32 the winograd43 output is -2,811,388 instead of 4,645,152. Less extreme data also gets there. For example, post-ReLU activations with mean about 63 and a predominantly positive filter (weights mean about 63) cross the threshold at about 128 input channels. Typical zero-mean weights stay about 10-30 times below it. We have not measured this on real models.

Checked with an exact integer replica of the scalar transform code (every short/int wrapped to its width). It matches the direct convolution on 300/300 random tiles below the threshold. Not run on hardware, and ncnn was not built.

A minor point on the float division: for 1,864,137 ≤ |t| ≤ 3,728,270, the SIMD paths' `cvttps(float(X) * float(1/576))` is off by one from the exact quotient in about 3% of values. This was checked exhaustively over all non-wrapping t.

## Suggested fix

Either of the following:

1. Do the output transform and the division in int64. The int32 gemm accumulators are still right modulo 2^32, but the gemm sum itself must also fit, so this alone does not lift the limit. Widening the gemm accumulator, or splitting K into chunks of at most 9 input channels and summing the chunks in int64, removes it completely (max |U·V| = 232,257,600 per channel).
2. One-line guard: use winograd23 (headroom 2^31/4) or the packed int8 path when `num_input >= 26`, i.e. when 9·127²·num_input·576 ≥ 2^31.

(We did not check whether dividing part of the 576 between the two output passes is exact. The intermediate values are not obviously multiples of 24, so we do not suggest that.)

## Searched before filing

ncnn issues and PRs for "winograd int8 overflow", "winograd43 int8", and "int8 winograd wrong / mismatch / accuracy / precision". Read PR #1354 ("solve the overflow problem of weight conversion", 2019, an earlier implementation). No report of the int32 headroom found.
