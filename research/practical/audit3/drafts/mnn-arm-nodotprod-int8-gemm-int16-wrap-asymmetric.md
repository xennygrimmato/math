<!-- DRAFT for the owner to review. Not filed. Target: github.com/alibaba/MNN issues. -->

# ARM int8 GEMM without dotprod wraps in int16 when weights and activations are both -128 (asymmetric 8-bit weights + dynamic asymmetric activations)

**Commit read:** `73d5297bc3cfa9ad274488aec25e6cb1acc7d474` (2026-11-27).

## Where

`source/backend/cpu/arm/arm64/MNNGemmInt8AddBiasScale_16x4_Unit.S`, e.g. lines 155-171 and 216-234 (same scheme in
`arm32/MNNGemmInt8AddBiasScale_16x4_Unit.S` with `vmull.s8`/`vmlal.s8`/`vpadal.s16`):

```
smull  v8.8h, v0.8b,  v4.8b      // lane i = w[i]   * a[i]
smlal2 v8.8h, v0.16b, v4.16b     // lane i += w[i+8] * a[i+8]   (16-bit, wraps)
sadalp v16.4s, v8.8h
```

Each 16-bit lane holds two int8 x int8 products before it is widened. That is exact only if no lane reaches
(-128)(-128) + (-128)(-128) = 32768. Issue #343 (2019) asked about exactly these three instructions; the answer was
"127 * 127 * 2 = 32258 < 32767". That bound assumes both operands stay in [-127, 127], and two newer features break it:

* **8-bit asymmetric weights** contain -128. The converter uses `clampMin = -threshold - 1` = -128
  (`tools/converter/source/common/WeightQuantAndCoding.cpp` 164-167), and `IDSTEncoder.hpp` (113, 313) stores
  `round((w - min)/alpha) + clampMin`, so the minimum of every (output channel, block) encodes to -128.
  `transformers/llm/export/utils/torch_utils.py` 67-78 does the same (`--sym` is off by default; `--quant_bit 8`).
* **Dynamic asymmetric activations** contain -128. `MNNAsyQuantInfo_FP32` sets qbias = roundf(-min*255/range) - 128
  (`compute/CommonOptFunction.cpp` 584-590), and `MNNAsyQuantFunc` clamps to [-128, 127] (417-462). So the row minimum
  maps to -128, and after a ReLU every zero maps to -128. This quantiser runs on every decode step
  (`inputPlane == 1` makes `mUseBatchQuan = false`, so `BatchAsyDynamicQuant` runs, `ConvInt8TiledExecutor.cpp` 2413),
  and always with `DYNAMIC_QUANT_OPTIONS=2`.

The kernel runs on ARMv7 and on ARMv8 cores without dotprod (`MNNCoreInt8FunctionInit`, `compute/Int8FunctionsOpt.cpp`
2683; replaced only `if (core->supportSDot)`), e.g. Cortex-A53/A72/A73 (Raspberry Pi 3/4) and 32-bit builds. It is
used for low-memory dynamic int8 convolutions and linears (`ConvolutionFloatFactory.cpp` 143-154: `Memory_Low` with
quantised weights creates `DenseConvInt8TiledExecutor` regardless of sdot). The non-NEON C reference
(`Int8FunctionsOpt.cpp` 1568-1615) sums in int32 and does not wrap, so NEON and reference builds disagree.

## Minimal witness (inputs MNN's own quantisers produce)

K = 16 (one 16-byte chunk), one output channel:

* float weights `[-1]*15 + [+1]` (8-bit asymmetric, one block) give qw = `[-128]*15 + [127]`;
* float activations after ReLU `[0]*15 + [1]` (asymmetric dynamic quant) give qa = `[-128]*15 + [127]`.

| | int32 dot of the codes | float output |
|---|---|---|
| exact (C reference) | 261,889 | 1.0 |
| ARM no-dotprod kernel | -196,863 (7 lanes wrap, 7 x -65,536) | 1.0 - 14.11 |

Every byte but one in the chunk is the minimum, so the result does not depend on how the packer orders K inside the
16-byte chunk.

## How often (our replica, not run on hardware)

The lane overflows **only** when all four bytes of the pair are -128 (z3: no other overflow exists for operands in
[-128,127]). So a lane wraps only when weights tie at a block minimum and activations tie at the row minimum. Results
for K = 4096, 8-bit asymmetric weights, one block per row:

| weights | activations | dot products with at least one wrapped lane |
|---|---|---|
| Gaussian float | ReLU | 0 / 2000 |
| Gaussian float | SiLU | 0 / 500 |
| Gaussian clipped below at -2 | ReLU | 499 / 2000 |
| ternary {-1,0,1} (e.g. a ternary/QAT checkpoint exported at 8 bit) | ReLU | 500 / 500 |
| ternary | SiLU (8% of codes are -128: the flat minimum) | 376 / 500 |
| values on a 4-bit grid | ReLU | 440 / 500 |
| ternary | Gaussian | 0 / 500 |

Ordinary float weights rarely tie at their minimum, so typical FP checkpoints are probably unaffected. The trigger is
weights that already sit on a grid (QAT, ternary, re-exported low-bit checkpoints, clipped layers), combined with
activations that have a flat minimum (ReLU zeros, SiLU/GELU). We have not measured real models.

## Suggested fix (any one)

1. Keep one operand >= -127 for this kernel, as `CPUTFQuantizedConv2D.cpp` 234-237 already does for weights
   (`if (dstX[0] == -128) dstX[0] = -127;`). For example, clamp asymmetric weights to -127 when they are reordered for
   `MNNGemmInt8AddBiasScale_16x4_Unit` (and `arm32`), or use `int8Min = -127` in `MNNAsyQuantFunc` when sdot is
   absent. z3: with one operand in [-127,127] the lane range is [-32512, 32512], margin 255.
2. Or widen after every product (`smull` + `sadalp`, then `smull2` + `sadalp`) in the two kernels. This costs one extra
   `sadalp` per pair.

## Searched before drafting

MNN issues and PRs (GitHub search, separately for issues and pull requests): `int16 overflow`, `smlal`,
`overflow int8 arm`, `dotprod int8 wrong`, `A53 int8`, `A72`, `Raspberry int8`, `MNNGemmInt8AddBiasScale_16x4_Unit`,
`low memory armv8`. Only #343 (above, 2019, before asymmetric weights and dynamic quantisation existed) is about this
lane. #5191 is about dynamic-quant drift on sdot/i8mm machines and is unrelated.

*Evidence: reading of the quoted lines; exact integer replica of the converter's weight quantiser, the dynamic
activation quantiser and the lane arithmetic (`research/practical/audit3/replicas/mnn_arm_nodot_int16_pair.py`); z3
certificate (`smt/lane_table3.py`). Not run on ARM hardware, and MNN was not built.*
