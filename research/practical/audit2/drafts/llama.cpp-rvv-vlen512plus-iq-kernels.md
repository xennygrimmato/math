<!-- DRAFT for the owner to review. Not filed. Target: github.com/ggml-org/llama.cpp issues ("Eval bug" / "Misc. bug" template). -->

# ggml-cpu (RVV, VLEN >= 512/1024): IQ3_XXS and IQ2_S dot products return wrong results; several VLEN-512/1024 kernels rely on tail/mask-undisturbed behaviour

**Component:** `ggml/src/ggml-cpu/arch/riscv/quants.c`, commit `115deee8ecfbbacb1ab8a6137b62aac1f2f0724d` (unchanged on master as of 2026-11-28). All lines below were added in #22754 ("extend RVV quantization vec dot to higher VLENs").

## 1. `ggml_vec_dot_iq3_xxs_q8_K_vl1024`: sub-blocks 2..7 are read from the wrong place (definite bug)

Line 5447, inside the loop over the 8 sub-blocks:

```c
vint32m1_t v_partial_sum = __riscv_vwredsum_vs_i16m4_i32m1(v_accum, v_zero, 32);
...
v_accum = __riscv_vslidedown_vx_i16m4(v_accum, 32, 32);
```

The slide is executed with `vl = 32`, so only elements 0..31 of the new `v_accum` are defined. Elements 32..255 are tail elements. Under the default (tail-agnostic) policy they either keep their old value or become all ones. The next iteration slides those tail elements down again, so:

* if the tail keeps its value (QEMU's default, and most hardware), iterations j = 2..7 all read sub-block 1 again;
* if the tail is written with ones, iterations j = 2..7 read 32 times -1.

Neither policy gives the right answer. The dispatcher sends every VLEN >= 1024 here (line 5469, `default: // 1024 and above`).

**Fix (one line):** slide the whole register, `v_accum = __riscv_vslidedown_vx_i16m4(v_accum, 32, 256);`. Alternatively, reduce `__riscv_vslidedown_vx_i16m4(v_dot, 32*j, 32)` without keeping a running register.

## 2. `ggml_vec_dot_iq2_s_q8_K_vl1024`: the two 16-element scales of every sub-block are swapped (definite bug)

Line 4189:

```c
vuint8m1_t v_nib = __riscv_vmerge_vvm_u8m1(v_lo_g, v_hi_g, m_even, 16);
```

`vmerge.vvm` gives `mask ? second operand : first operand`, so even positions get the **high** nibble. Even positions are s0, s2, ..., the first 16 elements of each 32-element sub-block. `quantize_row_iq2_s_impl` (ggml-quants.c 5398-5401) and `ggml_vec_dot_iq2_s_q8_K_generic` use the **low** nibble for the first 16 elements. The kernel therefore computes `ls2*sumi1 + ls1*sumi2` instead of `ls1*sumi1 + ls2*sumi2`. The same file already uses this operand order correctly for IQ1_S (`vmerge(delta_neg, delta_pos, mask)`, line 2775). The dispatcher sends every VLEN other than 128, 256 and 512 here (line 4225, `default`).

**Fix (one line):** `__riscv_vmerge_vvm_u8m1(v_hi_g, v_lo_g, m_even, 16)`.

## 3. Correct only when tail/mask elements are left undisturbed (latent, depends on the implementation)

The RVV C intrinsics give no-suffix intrinsics a tail-agnostic policy and `_m` intrinsics a tail- and mask-agnostic policy (rvv-intrinsic-doc, "Policy"). Agnostic elements are indeterminate. The following kernels read such elements back:

* `ggml_vec_dot_q3_K_q8_K_vl512` / `_vl1024` (lines 1462-1470, 1580-1588) and `ggml_vec_dot_q6_K_q8_K_vl512` / `_vl1024` (lines 2593-2601, 2693-2701):
  * `vaux = __riscv_vwmacc_vx_i32m2(vaux, s_lo, va, 16)` leaves elements 16..31 as tail;
  * the following `__riscv_vwmacc_vx_i32m2_m(va_mask, vaux, s_hi, va, 32)` accumulates into that tail and leaves elements 0..15 mask-agnostic.
* `ggml_vec_dot_iq1_m_q8_K_vl512` (lines 3528-3566) and `_vl1024` (lines 3666-3703), where the masked updates use vl = 32 and 48 on a 64-element accumulator: the same pattern.
* `ggml_vec_dot_iq2_xxs_q8_K_vl512` (line 4769, used for every VLEN >= 512): `dot_all = __riscv_vslidedown_vx_i16m8(dot_all, j*32, 32);` slides by a cumulative offset (0, 32, 96, 192, ...). It returns the right blocks only because the tail keeps the unslid data and the compiler slides in place.

On an implementation that writes ones into agnostic elements (allowed by the spec; QEMU `rvv_ta_all_1s=true,rvv_ma_all_1s=true`), these give wrong results. **Fix:** use the `_tu` / `_tumu` policy variants (e.g. `__riscv_vwmacc_vx_i32m2_tu(...)`, `__riscv_vwmacc_vx_i32m2_tumu(va_mask, ...)`). For IQ2_XXS, reduce a temporary `__riscv_vslidedown_vx_i16m8(dot_all, j*32, 32)` without assigning it back.

## Minimal witnesses (emulated from the RVV spec, not run on hardware)

* IQ3_XXS, VLEN 1024: an activation block that is non-zero only in elements 64..95 (sub-block 2), e.g. `quantize_row_q8_K` of a row that is 1.0 there and 0 elsewhere.
  * The kernel returns 0 for **every** IQ3_XXS weight block on tail-undisturbed hardware, because it reads sub-block 1 instead.
  * The reference returns d·Σ over sub-block 2. For an all-zero IQ3_XXS block (grid value 4, scale nibble 0) and q8 = 1 there, the integer sum is 128 against 0 (or -192 with an all-ones tail).
  * On 200 random blocks, 200/200 differ.
* IQ2_S, VLEN >= 1024: an activation block that is non-zero only in elements 0..15, with `scales[0] = 0xF0` (low scale 1, high scale 31).
  * Reference integer sum 128, kernel 3968.
  * The two scales of a sub-block differ in almost every real IQ2_S block, because the quantiser picks them independently per 16 elements. 200/200 random blocks differ.
* Q6_K vl512 accumulator pattern with an all-ones agnostic policy: 320456 instead of 300108 (two loop iterations, random products).

## Why the tests did not catch this

#22754 says the kernels were "functionally tested through `test-quantize-fns` for VLENs 512-bit and 1024-bit with QEMU". `test-quantize-fns` only runs vec_dot for types with a CPU `from_float`. IQ2_XXS, IQ2_XS, IQ2_S, IQ3_XXS, IQ3_S, IQ1_S and IQ1_M have none (ggml-cpu.c 346-386), so their vec_dot kernels are never exercised. QEMU's default tail/mask policy is undisturbed, which hides section 3.

## Where it runs

* RVV builds on cores with VLEN = 1024 (e.g. SpacemiT X100 cores, per #25397) for IQ3_XXS and IQ2_S models.
* Section 3 applies at VLEN >= 512.

## Searched before filing

llama.cpp issues and PRs for: "riscv"/"rvv" (all 187 results, sorted by update), "vl1024 OR vl512 OR VLEN 1024", "riscv iq3_xxs / iq2_s / iq2_xxs", "tail agnostic / mask agnostic / vslidedown / vmerge / rvv_ta_all_1s". Also read the #22754 discussion and the closed #25397. No report of these problems was found.
