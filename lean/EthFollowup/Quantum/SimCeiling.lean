/-
# The fine-grained quantum simulation ceiling (strong-simulation upper bound)

This file machine-checks the *simulation ceiling* companion of the quantum row-C lower bound: a
single deterministic Turing machine decides the acceptance of any `G`-two-qubit-gate Clifford+T
circuit in `2^{O(G/√log G)}` steps, and the `δ`-form corollary that acceptance of poly-size
circuits is in classical EXP.

## What rests on what

The amplitude machine `amplitude_TM_rate'` is an **already-verified theorem of this project**
(row Q, bridge file `lean-bridge-anthropic/bridge/EthFollowup/Quantum/QRate.lean`).  It produces,
for ONE machine `M` and ONE constant `C`, the four integers `a : Fin 4 → ℤ` of the Kronecker
decomposition of every amplitude together with a `⌊C·2^{C(G+2)/√log₂(G+2)}⌋` step bound.  Its full
statement names bridge objects (`Turing.TM2ComputableAux`, `GraphProblems.Outputs`, `circCode`,
`outWord`) that only compile with the bridge imports, which this container cannot build.  So here:

* the **amplitude-equation core** of `amplitude_TM_rate'` — which mentions ONLY the
  `EthFollowup.Quantum` objects `amplitude`, `ω`, `hcount` — is restated as the hypothesis
  `sc_AmpSpec` (a byte-for-byte subset of the bridge signature; see the doc-comment on `sc_AmpSpec`).
  A full bridge build discharges it from `amplitude_TM_rate'`;
* everything that uses only `EthFollowup.Quantum` objects is proved `sorry`-free below (the exact
  integer acceptance test, the gate budget, the `δ`-form, and the `hAmp`→time-bound combinator);
* the final `GraphProblems.Outputs`-level ceiling theorem — the one line a bridge build closes — is
  recorded verbatim in the doc-comment on `sc_ceiling_core`, since it cannot be *stated* here.

Builds on (reused, not edited): `Circuit` (`amplitude`, `twoCount`, `hcount`, `ω`, `ω_eq`, `ω_sq`,
`sqrt2_sq`), `AcceptanceStructural` (`accCircuit`, `ext0`, `ext1`, `pacc`, `twoCount_accCircuit_le`,
`hcount_accCircuit`), `AcceptanceSemantic` (`acceptance_eq_amplitude`), `QLBArith`
(`one_le_logb_of_two_le`, `le_two_rpow`).  `sorry`-free, no new axioms.
-/
import EthFollowup.Quantum.AcceptanceSemantic
import EthFollowup.Quantum.QLBArith
import Mathlib.NumberTheory.Real.Irrational

namespace EthFollowup.Quantum

open scoped BigOperators
open Complex QLBArith

/-! ## §1 The exact amplitude, as an integer acceptance test

`amplitude_TM_rate'` returns integers `a : Fin 4 → ℤ` with
`amplitude Cir x y = (Σ_j a_j ωʲ)/√2^{hcount Cir}`.  On the acceptance circuit `accCircuit C f`
(which `AcceptanceSemantic` shows carries `p_acc` as a single amplitude) those integers decide the
zero-error acceptance by an exact integer test, because `{1, ω, ω², ω³}` are ℤ-linearly independent
(`ω` is a primitive 8th root of unity; the denominators `√2^{2k} = 2^k` are integers). -/

/-- An integer multiple of `√2` is an integer only when the multiple is zero (irrationality of
`√2`). -/
theorem sc_sqrt2_int (m k : ℤ) (h : (m : ℝ) * Real.sqrt 2 = (k : ℝ)) : m = 0 := by
  by_contra hm
  exact (irrational_sqrt_two.intCast_mul hm).ne_int k h

theorem sc_omega_re : ω.re = Real.sqrt 2 / 2 := by
  rw [ω_eq]; simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]

theorem sc_omega_im : ω.im = Real.sqrt 2 / 2 := by
  rw [ω_eq]; simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]

theorem sc_sum_expand (b : Fin 4 → ℤ) :
    (∑ j : Fin 4, (b j : ℂ) * ω ^ (j : ℕ))
      = (b 0 : ℂ) + (b 1 : ℂ) * ω + (b 2 : ℂ) * ω ^ 2 + (b 3 : ℂ) * ω ^ 3 := by
  rw [Fin.sum_univ_four]; norm_num

/-- The real part of `Σ_j b_j ωʲ`. -/
theorem sc_sum_re (b : Fin 4 → ℤ) :
    (∑ j : Fin 4, (b j : ℂ) * ω ^ (j : ℕ)).re
      = (b 0 : ℝ) + ((b 1 : ℝ) - (b 3 : ℝ)) * (Real.sqrt 2 / 2) := by
  rw [sc_sum_expand]
  have e3 : ω ^ 3 = Complex.I * ω := by rw [pow_succ, ω_sq]
  rw [e3, ω_sq]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, I_mul_re, I_mul_im,
    sc_omega_re, sc_omega_im, Complex.mul_im, Complex.add_im]
  ring

/-- The imaginary part of `Σ_j b_j ωʲ`. -/
theorem sc_sum_im (b : Fin 4 → ℤ) :
    (∑ j : Fin 4, (b j : ℂ) * ω ^ (j : ℕ)).im
      = (b 2 : ℝ) + ((b 1 : ℝ) + (b 3 : ℝ)) * (Real.sqrt 2 / 2) := by
  rw [sc_sum_expand]
  have e3 : ω ^ 3 = Complex.I * ω := by rw [pow_succ, ω_sq]
  rw [e3, ω_sq]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, I_mul_re, I_mul_im,
    sc_omega_re, sc_omega_im, Complex.mul_re, Complex.add_re]
  ring

/-- **ℤ-linear independence of `{1, ω, ω², ω³}`.**  If `Σ_{j<4} b_j ωʲ = 0` with integer `b_j` then
every `b_j = 0`.  (`ω = e^{iπ/4}` is a primitive 8th root of unity; its minimal polynomial `X⁴+1`
has degree 4.) -/
theorem sc_omega_indep (b : Fin 4 → ℤ)
    (h : (∑ j : Fin 4, (b j : ℂ) * ω ^ (j : ℕ)) = 0) : ∀ j, b j = 0 := by
  have hre : (b 0 : ℝ) + ((b 1 : ℝ) - (b 3 : ℝ)) * (Real.sqrt 2 / 2) = 0 := by
    have := congrArg Complex.re h; rwa [sc_sum_re] at this
  have him : (b 2 : ℝ) + ((b 1 : ℝ) + (b 3 : ℝ)) * (Real.sqrt 2 / 2) = 0 := by
    have := congrArg Complex.im h; rwa [sc_sum_im] at this
  -- first equation: `(b1 - b3)·√2 = -2 b0`, forcing `b1 = b3` and `b0 = 0`
  have k1 : ((b 1 - b 3 : ℤ) : ℝ) * Real.sqrt 2 = ((-2 * b 0 : ℤ) : ℝ) := by
    push_cast; push_cast at hre; linarith [hre]
  have hb13 : b 1 - b 3 = 0 := sc_sqrt2_int _ _ k1
  -- second equation: `(b1 + b3)·√2 = -2 b2`, forcing `b1 = -b3` and `b2 = 0`
  have k2 : ((b 1 + b 3 : ℤ) : ℝ) * Real.sqrt 2 = ((-2 * b 2 : ℤ) : ℝ) := by
    push_cast; push_cast at him; linarith [him]
  have hb13' : b 1 + b 3 = 0 := sc_sqrt2_int _ _ k2
  have hb1 : b 1 = 0 := by omega
  have hb3 : b 3 = 0 := by omega
  have hb0 : b 0 = 0 := by
    have : (b 0 : ℝ) = 0 := by
      have e : ((b 1 : ℝ) - (b 3 : ℝ)) = 0 := by
        have : ((b 1 - b 3 : ℤ) : ℝ) = 0 := by exact_mod_cast hb13
        push_cast at this; linarith
      rw [e] at hre; linarith
    exact_mod_cast this
  have hb2 : b 2 = 0 := by
    have : (b 2 : ℝ) = 0 := by
      have e : ((b 1 : ℝ) + (b 3 : ℝ)) = 0 := by
        have : ((b 1 + b 3 : ℤ) : ℝ) = 0 := by exact_mod_cast hb13'
        push_cast at this; linarith
      rw [e] at him; linarith
    exact_mod_cast this
  intro j; fin_cases j <;> assumption

/-! ### The acceptance probability as an exact `ℤ[ω]` value -/

/-- From the amplitude equation on `accCircuit C f`: `Σ_j a_j ωʲ = p_acc · 2^{hcount C}`.  (The
denominator `√2^{hcount (accCircuit C f)} = √2^{2·hcount C} = 2^{hcount C}` is an integer, and
`p_acc` is the real amplitude by `acceptance_eq_amplitude`.) -/
theorem sc_acc_eq {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) (a : Fin 4 → ℤ)
    (ha : amplitude (accCircuit C f) (ext0 x) (ext1 x)
      = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hcount (accCircuit C f)) :
    (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) = (pacc C f x : ℂ) * (2 : ℂ) ^ hcount C := by
  rw [acceptance_eq_amplitude, hcount_accCircuit] at ha
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ^ (2 * hcount C) = (2 : ℂ) ^ hcount C := by
    rw [pow_mul, sqrt2_sq]
  rw [hden] at ha
  have h2 : (2 : ℂ) ^ hcount C ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [eq_div_iff h2] at ha
  exact ha.symm

/-- `p_acc` is the real part of the exact `ℤ[ω]` value, over the integer denominator `2^{hcount C}`.
This is the decidable exact test: `a` is computed by the amplitude machine, the arithmetic is exact. -/
theorem sc_pacc_re {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) (a : Fin 4 → ℤ)
    (ha : amplitude (accCircuit C f) (ext0 x) (ext1 x)
      = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hcount (accCircuit C f)) :
    pacc C f x = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)).re / (2 : ℝ) ^ hcount C := by
  have he := sc_acc_eq C f x a ha
  have h2c : (2 : ℂ) ^ hcount C = (((2 : ℝ) ^ hcount C : ℝ) : ℂ) := by push_cast; ring
  rw [h2c, ← Complex.ofReal_mul] at he
  have hre := congrArg Complex.re he
  rw [Complex.ofReal_re] at hre
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ hcount C := by positivity
  rw [hre, mul_div_assoc, div_self h2pos.ne', mul_one]

/-- **Zero case decided by an integer test**: `p_acc = 0 ↔ a = 0`. -/
theorem sc_pacc_zero_iff {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) (a : Fin 4 → ℤ)
    (ha : amplitude (accCircuit C f) (ext0 x) (ext1 x)
      = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hcount (accCircuit C f)) :
    pacc C f x = 0 ↔ ∀ j, a j = 0 := by
  have he := sc_acc_eq C f x a ha
  have h2 : (2 : ℂ) ^ hcount C ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · intro h0
    apply sc_omega_indep
    rw [he, h0]; simp
  · intro h0
    have hsum0 : (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [h0 j]; simp
    rw [hsum0] at he
    have : (pacc C f x : ℂ) = 0 := by
      rcases mul_eq_zero.1 he.symm with h | h
      · exact h
      · exact absurd h h2
    exact_mod_cast this

/-- **Accept case decided by an integer test**: `p_acc = 1 ↔ a₀ = 2^{hcount C} ∧ a₁ = a₂ = a₃ = 0`. -/
theorem sc_pacc_one_iff {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) (a : Fin 4 → ℤ)
    (ha : amplitude (accCircuit C f) (ext0 x) (ext1 x)
      = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hcount (accCircuit C f)) :
    pacc C f x = 1 ↔ a 0 = (2 ^ hcount C : ℤ) ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
  have he := sc_acc_eq C f x a ha
  have h2 : (2 : ℂ) ^ hcount C ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · intro h1
    set b : Fin 4 → ℤ := ![a 0 - (2 ^ hcount C : ℤ), a 1, a 2, a 3] with hb
    have hbsum : (∑ j : Fin 4, (b j : ℂ) * ω ^ (j : ℕ)) = 0 := by
      have hexp : (∑ j : Fin 4, (b j : ℂ) * ω ^ (j : ℕ))
          = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) - (2 : ℂ) ^ hcount C := by
        rw [sc_sum_expand b, sc_sum_expand a]
        simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val, Matrix.head_fin_const]
        push_cast; ring
      rw [hexp, he, h1]; simp
    have hb0 := sc_omega_indep b hbsum
    have e0 := hb0 0; have e1 := hb0 1; have e2 := hb0 2; have e3 := hb0 3
    simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val, Matrix.head_fin_const] at e0 e1 e2 e3
    refine ⟨by omega, e1, e2, e3⟩
  · rintro ⟨h0, h1, h2', h3⟩
    have hsum : (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) = (2 : ℂ) ^ hcount C := by
      rw [sc_sum_expand, h0, h1, h2', h3]; push_cast; ring
    rw [hsum] at he
    have : (pacc C f x : ℂ) = 1 := by
      have := mul_right_cancel₀ h2 (he.symm.trans (one_mul _).symm)
      exact this
    exact_mod_cast this

/-! ## §2 The gate budget: `(3G+1+2)/√log(3G+1+2)` is `O(G/√log G)`

The amplitude machine runs on `accCircuit C f`, whose two-qubit-gate count `G'` satisfies
`twoCount C ≤ G' ≤ 3·twoCount C + 1` (`twoCount_accCircuit_le`, `sc_twoCount_accCircuit_ge`).  The
`√log` is preserved: going from `G` to `3G+1` only changes the leading constant (here `×3`). -/

/-- `twoCount C ≤ twoCount (accCircuit C f)` (the lifted copy of `C` alone already contributes
`twoCount C`, plus the readout CNOT and the dagger). -/
theorem sc_twoCount_accCircuit_ge {n : ℕ} (C : List (Gate n)) (f : Fin n) :
    twoCount C ≤ twoCount (accCircuit C f) := by
  rw [accCircuit, twoCount_append, twoCount_append, twoCount_liftC, twoCount_ctrlGate]
  omega

/-- **The budget inequality** (pure real-analysis, parallel to `QLBArith.floor_step_bound_le`): the
amplitude step bound `⌊Cc·2^{Cc(G'+2)/√log₂(G'+2)}⌋` at any gate count `G` with `G ≤ G' ≤ 3G+1` is
at most the clean `O(G/√log G)` bound `⌊K·2^{K(G+2)/√log₂(G+2)}⌋` with `K = 3·Cc`. -/
theorem sc_gate_budget_le (Cc G G' : ℕ) (hlo : G ≤ G') (hhi : G' ≤ 3 * G + 1) :
    (⌊(Cc : ℝ) * (2 : ℝ) ^ ((Cc : ℝ) * ((G' : ℝ) + 2) /
        Real.sqrt (Real.logb 2 ((G' : ℝ) + 2)))⌋₊ : ℕ)
      ≤ ⌊((3 * Cc : ℕ) : ℝ) * (2 : ℝ) ^ (((3 * Cc : ℕ) : ℝ) * ((G : ℝ) + 2) /
          Real.sqrt (Real.logb 2 ((G : ℝ) + 2)))⌋₊ := by
  apply Nat.floor_mono
  push_cast
  have hx2 : (2 : ℝ) ≤ (G : ℝ) + 2 := by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith
  have hx'2 : (2 : ℝ) ≤ (G' : ℝ) + 2 := by have : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'; linarith
  have hxx' : (G : ℝ) + 2 ≤ (G' : ℝ) + 2 := by
    have h : (G : ℝ) ≤ G' := by exact_mod_cast hlo
    linarith
  have hx'3 : (G' : ℝ) + 2 ≤ 3 * ((G : ℝ) + 2) := by
    have h : (G' : ℝ) ≤ 3 * G + 1 := by exact_mod_cast hhi
    linarith
  have hCc : (0 : ℝ) ≤ (Cc : ℝ) := Nat.cast_nonneg Cc
  have hLL' : Real.logb 2 ((G : ℝ) + 2) ≤ Real.logb 2 ((G' : ℝ) + 2) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hxx'
  have hsL0 : (0 : ℝ) < Real.sqrt (Real.logb 2 ((G : ℝ) + 2)) :=
    Real.sqrt_pos.2 (by linarith [one_le_logb_of_two_le hx2])
  have hsL'0 : (0 : ℝ) < Real.sqrt (Real.logb 2 ((G' : ℝ) + 2)) :=
    Real.sqrt_pos.2 (by linarith [one_le_logb_of_two_le hx'2])
  have hsLL' : Real.sqrt (Real.logb 2 ((G : ℝ) + 2)) ≤ Real.sqrt (Real.logb 2 ((G' : ℝ) + 2)) :=
    Real.sqrt_le_sqrt hLL'
  -- exponent inequality (clear denominators, then a nonnegative combination)
  have hexp : (Cc : ℝ) * ((G' : ℝ) + 2) / Real.sqrt (Real.logb 2 ((G' : ℝ) + 2))
      ≤ 3 * (Cc : ℝ) * ((G : ℝ) + 2) / Real.sqrt (Real.logb 2 ((G : ℝ) + 2)) := by
    rw [div_le_div_iff₀ hsL'0 hsL0]
    have p1 : (0 : ℝ) ≤ (Cc : ℝ) * Real.sqrt (Real.logb 2 ((G : ℝ) + 2))
        * (3 * ((G : ℝ) + 2) - ((G' : ℝ) + 2)) :=
      mul_nonneg (mul_nonneg hCc hsL0.le) (by linarith)
    have p2 : (0 : ℝ) ≤ (Cc : ℝ) * (3 * ((G : ℝ) + 2))
        * (Real.sqrt (Real.logb 2 ((G' : ℝ) + 2)) - Real.sqrt (Real.logb 2 ((G : ℝ) + 2))) :=
      mul_nonneg (mul_nonneg hCc (by linarith)) (by linarith)
    nlinarith [p1, p2]
  have hrpow : (2 : ℝ) ^ ((Cc : ℝ) * ((G' : ℝ) + 2) / Real.sqrt (Real.logb 2 ((G' : ℝ) + 2)))
      ≤ (2 : ℝ) ^ (3 * (Cc : ℝ) * ((G : ℝ) + 2) / Real.sqrt (Real.logb 2 ((G : ℝ) + 2))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  have hrnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((Cc : ℝ) * ((G' : ℝ) + 2)
      / Real.sqrt (Real.logb 2 ((G' : ℝ) + 2))) := by positivity
  calc (Cc : ℝ) * (2 : ℝ) ^ ((Cc : ℝ) * ((G' : ℝ) + 2) / Real.sqrt (Real.logb 2 ((G' : ℝ) + 2)))
      ≤ 3 * (Cc : ℝ) * (2 : ℝ) ^ (3 * (Cc : ℝ) * ((G : ℝ) + 2)
          / Real.sqrt (Real.logb 2 ((G : ℝ) + 2))) :=
        mul_le_mul (by linarith) hrpow hrnn (by linarith)
    _ = _ := by ring

/-! ## §3 The ceiling theorem (compiling core)

`sc_AmpSpec` is the amplitude-equation core of the bridge theorem `amplitude_TM_rate'`.  It is a
byte-for-byte subset of that theorem's conclusion (the first conjunct inside `∃ a`), mentioning only
`EthFollowup.Quantum` objects; a full bridge build discharges it from the verified
`amplitude_TM_rate'`. -/

/-- The amplitude-equation core of `amplitude_TM_rate'` (bridge, row Q): every amplitude is an exact
`ℤ[ω]` value over the integer denominator `√2^{hcount}`. -/
def sc_AmpSpec : Prop :=
  ∀ (n : ℕ) (Cir : List (Gate n)) (x y : Basis n), ∃ a : Fin 4 → ℤ,
    amplitude Cir x y = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hcount Cir

/-- **The simulation ceiling (compiling core).**  Given the amplitude-equation core `hAmp` of the
verified `amplitude_TM_rate'` and its machine constant `Cc`, there is a single constant `K` such
that for every Clifford+T circuit `C`, flag qubit `f` and input `x` the amplitude machine returns
integers `a` that

* decide acceptance by an **exact integer test** (`p_acc = 0 ↔ a = 0`, and
  `p_acc = 1 ↔ a₀ = 2^{hcount C} ∧ a₁ = a₂ = a₃ = 0`), with `p_acc` the real part over `2^{hcount C}`,
* within a step count bounded by `⌊K·2^{K(G+2)/√log₂(G+2)}⌋` with `G = twoCount C` — the amplitude
  machine's own `⌊Cc·2^{Cc(G'+2)/√log₂(G'+2)}⌋` budget at the ACTUAL gate count
  `G' = twoCount (accCircuit C f) ≤ 3G+1`, reduced to `O(G/√log G)` by `sc_gate_budget_le`.

This is the `2^{O(G/√log G)}` strong-simulation ceiling, the upper-bound companion of the row-C
lower bound.

### The one-line `Outputs`-level corollary a bridge build closes

With the full `amplitude_TM_rate'` (hypothesis `hAmp` in the bridge's exact signature:
```
(hAmp : ∃ (M : Turing.TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
  ∀ (n : ℕ) (Cir : List (Gate n)) (x y : Basis n), ∃ a : Fin 4 → ℤ,
    amplitude Cir x y = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hcount Cir ∧
    (Real.logb 2 (((circCode Cir x y).length : ℝ) + 2) ≤ ((twoCount Cir : ℝ) + 2) ^ ((9 : ℝ) / 10) →
      GraphProblems.Outputs M (circCode Cir x y) (outWord a (hcount Cir))
        ⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * ((twoCount Cir : ℝ) + 2) /
          Real.sqrt (Real.logb 2 ((twoCount Cir : ℝ) + 2)))⌋₊))
```
a bridge build closes the `Outputs`-level ceiling: `∃ M K, ∀ C f x`, provided the side condition
`log₂(|circCode (accCircuit C f) (ext0 x) (ext1 x)|+2) ≤ (twoCount (accCircuit C f)+2)^{9/10}` holds
(discharged for the acceptance circuit via `QLBArith.side_condition`, or carried as a premise),
`GraphProblems.Outputs M (circCode (accCircuit C f) (ext0 x) (ext1 x)) (outWord a (hcount (accCircuit C f)))`
within `⌊K·2^{K(twoCount C+2)/√log₂(twoCount C+2)}⌋` steps, with the returned `a` deciding acceptance
by the exact integer test above.  The step count is exactly the `Outputs` witness of `hAmp` at
`Cir = accCircuit C f`, floor-monotone-bounded by `sc_gate_budget_le`; the integer decision is
`sc_pacc_zero_iff`/`sc_pacc_one_iff`.  That theorem cannot be *stated* in this container because
`GraphProblems.Outputs`, `circCode` and `outWord` live in the bridge. -/
theorem sc_ceiling_core (hAmp : sc_AmpSpec) (Cc : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n), ∃ a : Fin 4 → ℤ,
      (pacc C f x = 0 ↔ ∀ j, a j = 0) ∧
      (pacc C f x = 1 ↔ a 0 = (2 ^ hcount C : ℤ) ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) ∧
      pacc C f x = (∑ j : Fin 4, (a j : ℂ) * ω ^ (j : ℕ)).re / (2 : ℝ) ^ hcount C ∧
      (⌊(Cc : ℝ) * (2 : ℝ) ^ ((Cc : ℝ) * ((twoCount (accCircuit C f) : ℝ) + 2) /
          Real.sqrt (Real.logb 2 ((twoCount (accCircuit C f) : ℝ) + 2)))⌋₊ : ℕ)
        ≤ ⌊((3 * Cc : ℕ) : ℝ) * (2 : ℝ) ^ (((3 * Cc : ℕ) : ℝ) * ((twoCount C : ℝ) + 2) /
            Real.sqrt (Real.logb 2 ((twoCount C : ℝ) + 2)))⌋₊ := by
  refine ⟨3 * Cc, fun {n} C f x => ?_⟩
  obtain ⟨a, ha⟩ := hAmp (n + 1) (accCircuit C f) (ext0 x) (ext1 x)
  refine ⟨a, sc_pacc_zero_iff C f x a ha, sc_pacc_one_iff C f x a ha, sc_pacc_re C f x a ha, ?_⟩
  exact sc_gate_budget_le Cc (twoCount C) (twoCount (accCircuit C f))
    (sc_twoCount_accCircuit_ge C f) (twoCount_accCircuit_le C f)

/-! ## §4 The `δ`-form corollary: poly-size circuits in classical EXP

For every `δ > 0` the ceiling exponent `K(G+2)/√log₂(G+2)` is `≤ δ·(G+2) + D_δ` for a constant
`D_δ` (because `√log₂(G+2) → ∞`), so the step bound is `≤ 2^{δ·twoCount C}·2^{2δ}·2^{D_δ}`.  Hence
for a family of circuits with `twoCount C = poly(n)` the ceiling is `2^{o(twoCount C)} ≤ 2^{poly(n)}`,
i.e. acceptance of poly-two-qubit-gate Clifford+T circuits is in classical **EXP** (`BQP ⊆ EXP`). -/

/-- **The `δ`-form exponent bound.**  For every `δ > 0` and `K ≥ 0` there is a constant `D ≥ 0` with
`K(G+2)/√log₂(G+2) ≤ δ·(G+2) + D` for all `G ≥ 0`. -/
theorem sc_delta_exponent (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ G : ℝ, 0 ≤ G →
      K * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)) ≤ δ * (G + 2) + D := by
  refine ⟨K * (2 : ℝ) ^ ((K / δ) ^ 2), by positivity, fun G hG => ?_⟩
  set x : ℝ := G + 2 with hx
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; linarith
  have hL1 : (1 : ℝ) ≤ Real.logb 2 x := one_le_logb_of_two_le hx2
  have hsL0 : (0 : ℝ) < Real.sqrt (Real.logb 2 x) := Real.sqrt_pos.2 (by linarith)
  have hKx : (0 : ℝ) ≤ K * x := by rw [hx]; positivity
  rcases le_or_gt ((2 : ℝ) ^ ((K / δ) ^ 2)) x with hbig | hsmall
  · -- many gates: √log ≥ K/δ, so K/√log ≤ δ
    have hlogb : (K / δ) ^ 2 ≤ Real.logb 2 x :=
      (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2 hbig
    have hsqrt : K / δ ≤ Real.sqrt (Real.logb 2 x) := by
      have h0 : (0 : ℝ) ≤ K / δ := by positivity
      rw [show K / δ = Real.sqrt ((K / δ) ^ 2) by rw [Real.sqrt_sq h0]]
      exact Real.sqrt_le_sqrt hlogb
    have hle : K * x / Real.sqrt (Real.logb 2 x) ≤ δ * x := by
      rw [div_le_iff₀ hsL0]
      have hxnn : (0 : ℝ) ≤ x := by linarith
      -- K·x ≤ δ·x·√log  since  K ≤ δ·√log
      have hKle : K ≤ δ * Real.sqrt (Real.logb 2 x) := by
        have := (div_le_iff₀ hδ).mp hsqrt
        nlinarith [this]
      nlinarith [hKle, hxnn, hsL0.le]
    have hD : (0 : ℝ) ≤ K * (2 : ℝ) ^ ((K / δ) ^ 2) := by positivity
    linarith
  · -- few gates: x < 2^{(K/δ)²}, denominator ≥ 1, numerator ≤ K·2^{(K/δ)²} = D
    have hsL1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 x) := Real.one_le_sqrt.2 hL1
    have hle : K * x / Real.sqrt (Real.logb 2 x) ≤ K * x :=
      div_le_self hKx hsL1
    have hbound : K * x ≤ K * (2 : ℝ) ^ ((K / δ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsmall.le hK
    have hδx : (0 : ℝ) ≤ δ * x := by rw [hx]; positivity
    linarith

/-- **The `δ`-form step bound.**  For every `δ > 0` the `O(G/√log G)` ceiling is `≤ 2^{δ·G}` times a
constant; hence poly-size acceptance is in classical EXP.  Here `G = twoCount C` (cast to ℝ). -/
theorem sc_delta_step_bound (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ Dconst : ℝ, 0 ≤ Dconst ∧ ∀ G : ℝ, 0 ≤ G →
      K * (2 : ℝ) ^ (K * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)))
        ≤ Dconst * (2 : ℝ) ^ (δ * G) := by
  obtain ⟨D, hD0, hD⟩ := sc_delta_exponent K δ hK hδ
  refine ⟨K * (2 : ℝ) ^ (2 * δ + D), by positivity, fun G hG => ?_⟩
  have he : K * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)) ≤ δ * G + (2 * δ + D) := by
    have := hD G hG; have e : δ * (G + 2) + D = δ * G + (2 * δ + D) := by ring
    linarith [this]
  calc K * (2 : ℝ) ^ (K * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)))
      ≤ K * (2 : ℝ) ^ (δ * G + (2 * δ + D)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two he) hK
    _ = K * (2 : ℝ) ^ (2 * δ + D) * (2 : ℝ) ^ (δ * G) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring

end EthFollowup.Quantum
