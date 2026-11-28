/-
Lane bounds for integer SIMD dot-product kernels (llama.cpp / ggml, commit 115deee8).
Checked with Lean 4.36 + Mathlib (`lake env lean <this file>` inside research/ports/lean).

General lemma: a sum of n products a_i * b_i with |a_i| ≤ A and |b_i| ≤ Bd has |sum| ≤ n*A*Bd.
Instances:
* x86 AVX2 repack Q4_K (gemv/gemm_q4_K_8x8_q8_K): 16 products per int16 lane, a ∈ [0,15],
  b ∈ [-127,127]  ->  |lane| ≤ 30480 < 32768  (SAFE, margin 2287).
* IQ4_NL maddubs pair (x86 sign trick, RVV vl256 vwmacc): 2 products, |a|,|b| ≤ 127 -> 32258.
* RVV ggml_vec_dot_q4_K_q8_K_vl256: 32 products in one int16 reduction. 17 products always
  fit (32385); explicit 18- and 32-product inputs exceed 32767 (UNSAFE), and the int16
  wrap of the 32-product witness is computed below.
-/
import Mathlib

open Finset BigOperators

theorem sum_prod_bound (n : ℕ) (a b : Fin n → ℤ) (A Bd : ℤ) (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ Bd) :
    |∑ i, a i * b i| ≤ n * A * Bd := by
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A * Bd := by
        apply sum_le_sum; intro i _
        rw [abs_mul]
        exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hA
    _ = n * A * Bd := by simp [mul_assoc]

/-- x86 AVX2 repacked Q4_K kernels: one int16 lane receives 16 products q4*q8. -/
theorem x86_repack_q4K_lane (a b : Fin 16 → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 15) (hb : ∀ i, -127 ≤ b i ∧ b i ≤ 127) :
    |∑ i, a i * b i| < 2 ^ 15 := by
  have h := sum_prod_bound 16 a b 15 127 (by norm_num)
    (fun i => abs_le.mpr ⟨by linarith [(ha i).1], (ha i).2⟩)
    (fun i => abs_le.mpr ⟨(hb i).1, (hb i).2⟩)
  norm_num at h ⊢; omega

/-- IQ4_NL pair (maddubs after the sign trick, or two RVV vwmacc steps): |w|,|y| ≤ 127. -/
theorem iq4nl_pair (w0 w1 y0 y1 : ℤ) (h0 : |w0| ≤ 127) (h1 : |w1| ≤ 127)
    (g0 : |y0| ≤ 127) (g1 : |y1| ≤ 127) : |w0 * y0 + w1 * y1| < 2 ^ 15 := by
  have := sum_prod_bound 2 ![w0, w1] ![y0, y1] 127 127 (by norm_num)
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
  simp [Fin.sum_univ_two] at this; norm_num; omega

/-- RVV vl256 Q4_K: 17 products always fit in int16 ... -/
theorem rvv_q4K_17_fit (a b : Fin 17 → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 15) (hb : ∀ i, -127 ≤ b i ∧ b i ≤ 127) :
    |∑ i, a i * b i| < 2 ^ 15 := by
  have h := sum_prod_bound 17 a b 15 127 (by norm_num)
    (fun i => abs_le.mpr ⟨by linarith [(ha i).1], (ha i).2⟩)
    (fun i => abs_le.mpr ⟨(hb i).1, (hb i).2⟩)
  norm_num at h ⊢; omega

/-- ... but 18 products do not (witness q4 = 15, q8 = 127): 18*15*127 = 34290 ≥ 2^15. -/
theorem rvv_q4K_18_overflow : ∑ _i : Fin 18, (15 : ℤ) * 127 ≥ 2 ^ 15 := by decide

/-- The kernel's 32-product reduction on the witness (all q4 = 15, q8 = 127): the exact
value 60960 is returned as the int16 value -4576 (two's complement wrap, RVV vredsum.vs). -/
theorem rvv_q4K_32_wrap :
    (∑ _i : Fin 32, (15 : ℤ) * 127) = 60960 ∧
    ((60960 : BitVec 16).toInt = -4576) := by
  constructor
  · decide
  · decide
