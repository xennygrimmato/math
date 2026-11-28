<!-- Addendum to audit2/drafts/ncnn-int8-winograd43-int32-headroom.md. Not filed. -->

# Addendum: Winograd F(4,3) int8 overflow (all five architectures), division by 576, and Winograd F(2,3)

Commit `e8a008917ed6e477b14abf48ccb3a95fe6a778f6`.

1. **The same 576-scaled int32 output is on every CPU architecture (read, not grepped).** Each of these
   `convolution_3x3_winograd_int8.h` files has the same `ktm` kernel transform in `short` (×6 / ×4 rows), the ×4 on
   row 5 in the first output pass, and a final division by 576:

   | arch | kernel transform | scalar tail | SIMD division |
   |---|---|---|---|
   | arm | 4373 ff. | 5412-5466 | `vcvtq_s32_f32(... * 1/576)`, 5068-5077, 5287-5292 |
   | riscv | 834 ff. | 1300-1340, in `unsigned int` (defined wrap) | `vfcvt_rtz` (RTZ), 1227-1235 |
   | mips | 2809 ff. | 3835-3928 | `__msa_ftint_s_w` (rounding mode of MSACSR), 3528-3537, 3740-3745 |
   | loongarch | 3544 ff. | 4758-4848 | `xvftintrz` / `vftintrz` (RTZ), 4299-4304, 4428-4438, 4662 ff. |

   Selection: riscv, mips and loongarch use the x86 rule (inch > 8 or outch > 8, `use_winograd43_convolution` on by
   default). **ARM is different** (`convolution_arm.cpp` 1263-1268): it requires inch >= 8 and outch >= 8, and disables
   Winograd int8 when the CPU has asimddp. So on ARM the overflow affects only cores without dotprod (ARMv7, ARMv8.0
   such as A53/A72/A73). The RVV int8 Winograd came in with PR #7093.

2. **Division by 576, exhaustive over all 7,456,541 non-wrapping t.** The truncating SIMD paths (x86, arm, riscv,
   loongarch) are off by one for 116,508 values, with |t| in 1,864,137..2,097,149. MIPS's round-to-nearest
   `ftint_s_w` is exact for every one of them. So a one-line fix is to convert with round-to-nearest (`_mm*_cvtps_epi32`
   under the default MXCSR, `vcvtnq_s32_f32` on AArch64, `vfcvt_x_f` with RNE, `ftintrne`). This replaces the earlier
   suggestion for the division. It does not fix the int32 overflow.

3. **Winograd F(2,3) int8 is exact for inch <= 3698** (x86 header read line by line; kernel 3226-3280, input
   3730-3790, output 4240-4290, `>> 2` at 3864/3984/4128/4219-4222). Details:
   * The int16 bounds are |U| <= 1143 and |V| <= 508.
   * The output is X = 4t, built in wrapping int32 and then shifted right by 2.
   * It wraps from inch = 3699 at all-127 inputs: direct 536,950,539, Winograd23 -536,791,285.
   * The direct int8 paths wrap only from inch = 14,794.
   * Winograd23 runs only when the user turns `use_winograd43_convolution` off.
   * We record this as a contract limit, not a finding.

Evidence: `research/practical/audit3/replicas/ncnn_wino23_int8.py` (2000/2000 random tiles equal to direct
convolution), `ncnn_wino43_div576_modes.py` (exhaustive).
