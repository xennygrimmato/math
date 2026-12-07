/-
# Bounded-error variant of the quantum row-C bound: the arithmetic layer

`research/quantum-lb/bounded-error.md`. Pure arithmetic, Mathlib only, `sorry`-free; every helper
carries a `be_` prefix. Nothing here mentions circuits: the circuit-level meaning of each statement
is given in the doc-comments and in the research note.

## Results
* **Clifford+T probability gap** (§4 of the note). `be_norm_ne_zero`, `be_abs_mul_conj_ge_one`:
  a nonzero `a + b√2` (`a b : ℤ`) has `|a + b√2|·|a - b√2| ≥ 1`. `be_prob_gap`: if
  `p = (a + b√2)/2^k ≠ 0` and its Galois conjugate `p' = (a - b√2)/2^k` satisfies `|p'| ≤ 1`, then
  `|p| ≥ (1/4)^k`. (Circuit meaning: the conjugate of an outcome probability of a Clifford+T
  circuit with `k` Hadamard-type gates is the same outcome probability of the Galois-conjugate
  circuit, which is again unitary; hence a nonzero outcome probability is `≥ 4^{-k}`.)
* **Copy count of the AND amplifier** (§2). `be_and_copies`: `u + 3k < λk` gives
  `2^u·((1/2)^λ)^k < (1/8)^k`, i.e. completeness sum `< ` soundness floor.
* **Gap (PCP) threshold** (§5). `be_gap_sum_ge`, `be_sum_le_card_mul`, `be_gap_separates`.
* **Degree barrier, combinatorial core** (§6). `be_interval_sep`: if a value `h` lies outside
  `[m - S, M + S]` with `m ≤ 0 ≤ M` and `S ≥ 0`, then `S < |h|`. `be_min_ratio`: if
  `Σ_{z ≠ y} osc z < osc y · R` for every `y` of a nonempty finset of nonnegative weights, then
  `card - 1 < R`. `be_barrier_core` assembles them with the Chebyshev growth bound taken as a
  hypothesis (`|h y| ≤ osc y · T`).
-/
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EthFollowup.Quantum

open Finset

/-! ## 1. The norm form on `ℤ[√2]` and the probability gap -/

theorem be_conj_mul (a b : ℤ) :
    ((a : ℝ) + b * √2) * ((a : ℝ) - b * √2) = ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  push_cast
  linear_combination (-(b : ℝ) ^ 2) * h2

/-- A nonzero element `a + b√2` of `ℤ[√2]` has nonzero norm `a² - 2b²`. -/
theorem be_norm_ne_zero (a b : ℤ) (hx : (a : ℝ) + b * √2 ≠ 0) : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  intro hn
  have hab : a ^ 2 = 2 * b ^ 2 := by linarith
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by
      have : a ^ 2 = 0 := by simpa using hab
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    subst ha
    exact hx (by simp)
  · -- `√2 = |a| / |b|`, contradicting irrationality.
    have hbR : ((|b| : ℤ) : ℝ) ≠ 0 := by
      simp only [Int.cast_abs]; exact abs_ne_zero.mpr (by exact_mod_cast hb)
    have habR : ((a : ℝ)) ^ 2 = 2 * (b : ℝ) ^ 2 := by exact_mod_cast hab
    have hq : (((|a| : ℤ) : ℝ) / ((|b| : ℤ) : ℝ)) ^ 2 = 2 := by
      rw [div_pow]
      simp only [Int.cast_abs, sq_abs]
      rw [habR]
      field_simp
    have hnn : 0 ≤ ((|a| : ℤ) : ℝ) / ((|b| : ℤ) : ℝ) := by
      simp only [Int.cast_abs]; positivity
    have : √2 = ((|a| : ℤ) : ℝ) / ((|b| : ℤ) : ℝ) := by
      rw [← hq, Real.sqrt_sq hnn]
    exact irrational_sqrt_two.ne_rational _ _ this

/-- `|a + b√2| · |a - b√2| ≥ 1` for nonzero `a + b√2`. -/
theorem be_abs_mul_conj_ge_one (a b : ℤ) (hx : (a : ℝ) + b * √2 ≠ 0) :
    1 ≤ |(a : ℝ) + b * √2| * |(a : ℝ) - b * √2| := by
  rw [← abs_mul, be_conj_mul]
  have h := Int.one_le_abs (be_norm_ne_zero a b hx)
  rw [← Int.cast_abs]
  exact_mod_cast h

/-- **Probability gap.** If `p = (a + b√2)/2^k` is nonzero and its conjugate
`p' = (a - b√2)/2^k` has `|p'| ≤ 1`, then `|p| ≥ (1/4)^k`. -/
theorem be_prob_gap (a b : ℤ) (k : ℕ) (hp : ((a : ℝ) + b * √2) / 2 ^ k ≠ 0)
    (hc : |((a : ℝ) - b * √2) / 2 ^ k| ≤ 1) :
    (1 / 4 : ℝ) ^ k ≤ |((a : ℝ) + b * √2) / 2 ^ k| := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hx : (a : ℝ) + b * √2 ≠ 0 := by
    intro h; exact hp (by rw [h, zero_div])
  have hmul := be_abs_mul_conj_ge_one a b hx
  have hprod : (1 / 4 : ℝ) ^ k ≤
      |((a : ℝ) + b * √2) / 2 ^ k| * |((a : ℝ) - b * √2) / 2 ^ k| := by
    rw [abs_div, abs_div, abs_of_pos h2k, div_mul_div_comm, ← pow_two, ← pow_mul]
    have h4 : (1 / 4 : ℝ) ^ k = 1 / 2 ^ (k * 2) := by
      rw [mul_comm, pow_mul]; norm_num
      rw [one_div, inv_pow]
    rw [h4]
    exact div_le_div_of_nonneg_right hmul (by positivity)
  calc (1 / 4 : ℝ) ^ k
      ≤ |((a : ℝ) + b * √2) / 2 ^ k| * |((a : ℝ) - b * √2) / 2 ^ k| := hprod
    _ ≤ |((a : ℝ) + b * √2) / 2 ^ k| * 1 :=
        mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = _ := mul_one _

/-! ## 2. Copy count of the AND amplifier -/

/-- With error `η = 2^{-λ}` per run and `k` runs per literal, the completeness sum
`2^u · η^k` is below the soundness floor `8^{-k}` as soon as `u + 3k < λk`. -/
theorem be_and_copies (u k l : ℕ) (h : u + 3 * k < l * k) :
    (2 : ℝ) ^ u * ((1 / 2 : ℝ) ^ l) ^ k < (1 / 8 : ℝ) ^ k := by
  have h8 : (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ (3 * k) := by
    rw [pow_mul]; norm_num
  rw [h8, ← pow_mul]
  have hlt : (2 : ℝ) ^ (u + 3 * k) < 2 ^ (l * k) := pow_lt_pow_right₀ (by norm_num) h
  have e1 : (2 : ℝ) ^ u * (1 / 2) ^ (l * k) = 2 ^ (u + 3 * k) / 2 ^ (l * k) / 2 ^ (3 * k) := by
    rw [pow_add, one_div_pow]; field_simp
  have e2 : (1 / 2 : ℝ) ^ (3 * k) = 2 ^ (l * k) / 2 ^ (l * k) / 2 ^ (3 * k) := by
    rw [one_div_pow, div_self (by positivity)]
  rw [e1, e2]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact div_lt_div_of_pos_right hlt (by positivity)

/-! ## 3. The gap (PCP) threshold -/

/-- Soundness side: if every index of `B ⊆ s` has `p ≥ c`, and `p ≥ 0` on `s`, then
`#B · c ≤ Σ_s p`. -/
theorem be_gap_sum_ge {ι : Type*} (s B : Finset ι) (p : ι → ℝ) (c : ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hB : B ⊆ s) (hc : ∀ j ∈ B, c ≤ p j) :
    (B.card : ℝ) * c ≤ ∑ j ∈ s, p j := by
  calc (B.card : ℝ) * c = ∑ _j ∈ B, c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ B, p j := sum_le_sum hc
    _ ≤ ∑ j ∈ s, p j := sum_le_sum_of_subset_of_nonneg hB (fun j hj _ => hp j hj)

/-- Completeness side: `p ≤ η` on `s` gives `Σ_s p ≤ #s · η`. -/
theorem be_sum_le_card_mul {ι : Type*} (s : Finset ι) (p : ι → ℝ) (η : ℝ)
    (hp : ∀ j ∈ s, p j ≤ η) : ∑ j ∈ s, p j ≤ (s.card : ℝ) * η := by
  calc ∑ j ∈ s, p j ≤ ∑ _j ∈ s, η := sum_le_sum hp
    _ = (s.card : ℝ) * η := by rw [sum_const, nsmul_eq_mul]

/-- **Gap threshold.** With `≥ ρ·#s` indices at value `≥ c` in the soundness case and every value
`≤ η` in the completeness case, `η < ρ·c` separates the two sums by the threshold `ρ·c·#s`. -/
theorem be_gap_separates {ι : Type*} (s B : Finset ι) (p q : ι → ℝ) (c η ρ : ℝ)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hB : B ⊆ s) (hc : ∀ j ∈ B, c ≤ p j) (hρ : ρ * s.card ≤ B.card)
    (hc0 : 0 ≤ c) (hq : ∀ j ∈ s, q j ≤ η) (hηρ : η < ρ * c) (hs : s.Nonempty) :
    ∑ j ∈ s, q j < ρ * c * s.card ∧ ρ * c * s.card ≤ ∑ j ∈ s, p j := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨?_, ?_⟩
  · calc ∑ j ∈ s, q j ≤ (s.card : ℝ) * η := be_sum_le_card_mul s q η hq
      _ < (s.card : ℝ) * (ρ * c) := mul_lt_mul_of_pos_left hηρ hcard
      _ = ρ * c * s.card := by ring
  · calc ρ * c * s.card = (ρ * s.card) * c := by ring
      _ ≤ (B.card : ℝ) * c := mul_le_mul_of_nonneg_right hρ hc0
      _ ≤ ∑ j ∈ s, p j := be_gap_sum_ge s B p c hp hB hc

/-! ## 4. The degree barrier: combinatorial core -/

/-- If `h ∉ [m - S, M + S]` with `m ≤ 0 ≤ M` and `S ≥ 0`, then `S < |h|`. -/
theorem be_interval_sep (m M S h : ℝ) (hm : m ≤ 0) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hh : ¬ (m - S ≤ h ∧ h ≤ M + S)) : S < |h| := by
  rcases not_and_or.mp hh with h1 | h1
  · push Not at h1
    rw [abs_of_neg (by linarith)]; linarith
  · push Not at h1
    rw [abs_of_pos (by linarith)]; linarith

/-- If, for every `y` in a nonempty finset `s` of nonnegative weights,
`Σ_{z ∈ s, z ≠ y} osc z < osc y · R`, then `#s - 1 < R`. -/
theorem be_min_ratio {ι : Type*} [DecidableEq ι] (s : Finset ι) (osc : ι → ℝ) (R : ℝ)
    (hnn : ∀ y ∈ s, 0 ≤ osc y) (hs : s.Nonempty)
    (h : ∀ y ∈ s, ∑ z ∈ s.erase y, osc z < osc y * R) : (s.card : ℝ) - 1 < R := by
  obtain ⟨y0, hy0, hmin⟩ := s.exists_min_image osc hs
  have hsum : ((s.card : ℝ) - 1) * osc y0 ≤ ∑ z ∈ s.erase y0, osc z := by
    have hc : ((s.erase y0).card : ℝ) = (s.card : ℝ) - 1 := by
      rw [card_erase_of_mem hy0, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
        (Finset.card_ne_zero.mpr hs))]
      simp
    calc ((s.card : ℝ) - 1) * osc y0 = ∑ _z ∈ s.erase y0, osc y0 := by
          rw [sum_const, nsmul_eq_mul, hc]
      _ ≤ ∑ z ∈ s.erase y0, osc z :=
          sum_le_sum (fun z hz => hmin z (mem_of_mem_erase hz))
  have hlt := h y0 hy0
  have hpos : 0 < osc y0 := by
    rcases (hnn y0 hy0).lt_or_eq with hp | hp
    · exact hp
    · exfalso
      have h0 : 0 ≤ ∑ z ∈ s.erase y0, osc z :=
        sum_nonneg (fun z hz => hnn z (mem_of_mem_erase hz))
      rw [← hp, zero_mul] at hlt
      linarith
  have : ((s.card : ℝ) - 1) * osc y0 < R * osc y0 := by linarith
  exact lt_of_mul_lt_mul_right this hpos.le

/-- **Degree barrier, assembled** (§6 of the note). Data per critical variable `y ∈ s`: the range
`[m y, M y] ∋ 0` of its increment polynomial on `[0, η]`, its value `h y` at the flipped point, and
the Chebyshev growth hypothesis `|h y| ≤ (M y - m y) · T`. If the accept-set of every
`η`-correct witness misses the reject-set of every witness that flips `y` — i.e.
`h y ∉ [m y - S_y, M y + S_y]` with `S_y = Σ_{z ≠ y} (M z - m z)` — then `#s - 1 < T`. -/
theorem be_barrier_core {ι : Type*} [DecidableEq ι] (s : Finset ι) (m M h : ι → ℝ) (T : ℝ)
    (hs : s.Nonempty) (hm : ∀ y ∈ s, m y ≤ 0) (hM : ∀ y ∈ s, 0 ≤ M y)
    (hcheb : ∀ y ∈ s, |h y| ≤ (M y - m y) * T)
    (hsep : ∀ y ∈ s, ¬ (m y - ∑ z ∈ s.erase y, (M z - m z) ≤ h y ∧
        h y ≤ M y + ∑ z ∈ s.erase y, (M z - m z))) :
    (s.card : ℝ) - 1 < T := by
  apply be_min_ratio s (fun y => M y - m y) T
  · intro y hy; linarith [hm y hy, hM y hy]
  · exact hs
  · intro y hy
    have hS : 0 ≤ ∑ z ∈ s.erase y, (M z - m z) :=
      sum_nonneg (fun z hz => by
        linarith [hm z (mem_of_mem_erase hz), hM z (mem_of_mem_erase hz)])
    have := be_interval_sep (m y) (M y) _ (h y) (hm y hy) (hM y hy) hS (hsep y hy)
    exact lt_of_lt_of_le this (hcheb y hy)

end EthFollowup.Quantum
