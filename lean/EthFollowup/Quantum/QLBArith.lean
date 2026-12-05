/-
# Time-budget arithmetic for the Clifford+T two-qubit-gate lower bound

`research/quantum-lb/notes.md` §4 (the time budget) and §6 "Time" (the small-error case). Pure
real-analysis statements, Mathlib only; they plug into the expressions of
`EthFollowup.Quantum.amplitude_TM_rate'` (bridge, `QRate.lean`):

* step bound `⌊C · 2^{C·(G+2)/√log₂(G+2)}⌋` with `G = twoCount`;
* side condition `log₂(L+2) ≤ (G+2)^{9/10}` with `L` the length of `circCode`.

## Results
* `rate_exponent_le` (**√log cancellation**): if `8·C·K·a·ε ≤ γ`, then for every `c₁ ≥ 0`, from some
  `N` on, for `n ≤ ℓ ≤ a·n` and every real `0 ≤ G ≤ K·ε·ℓ·√log₂ ℓ + c₁·n`,
  `C·(G+2)/√log₂(G+2) ≤ (γ/2)·n`. No monotonicity of `x/√log x` is needed: the proof splits on
  `ℓ ≤ (G+2)²` (then `√log₂ ℓ ≤ 2√log₂(G+2)` and the `√log` cancels) versus `(G+2)² < ℓ ≤ a·n`
  (then `G+2 = O(√n)`). `ε` is fixed before `c₁` (`exists_rate_eps`, `rateEps`).
* `step_bound_le`, `floor_step_bound_le`, `total_bound_le`: the step bound (and its `⌊·⌋₊`) is
  `≤ 2^{γ·n}`; with an additive guess/build term `B·2^{c·ℓ^{4/5}}` the total is `≤ 2^{γ·n}`.
* `side_condition` (**side condition at the minimal gate count**): for `a ≥ 1`, `c ≥ 0`, from some
  `N` on, `G ≥ 2ℓ/a` and `log₂(L+2) ≤ c·ℓ^{4/5} + c` give `log₂(L+2) ≤ (G+2)^{9/10}`.
* `small_error_copies`: for `δ > 0`, `k = ⌈3/δ⌉₊`, `c ≥ 0`, from some `N` on, `n ≤ ℓ` and
  `u ≤ n + c·log₂ n` give `2^u · (2^{-δℓ})^k < (8^k)⁻¹`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace EthFollowup.Quantum

namespace QLBArith

/-- `y ≤ 2^y` for `y ≥ 0`. -/
theorem le_two_rpow (y : ℝ) (hy : 0 ≤ y) : y ≤ (2 : ℝ) ^ y := by
  have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (⌊y⌋₊ : ℝ) := by
    rw [Real.rpow_natCast]
    have : ⌊y⌋₊ + 1 ≤ 2 ^ ⌊y⌋₊ := Nat.lt_two_pow_self
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ (⌊y⌋₊ : ℝ) ≤ (2 : ℝ) ^ y :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hy)
  linarith

/-- `log₂ (2^m) = m` for a natural `m`, as an inequality usable for `ℓ ≥ 2^m`. -/
theorem logb_ge_of_ge_pow {m : ℕ} {ℓ : ℝ} (h : (2 : ℝ) ^ m ≤ ℓ) : (m : ℝ) ≤ Real.logb 2 ℓ := by
  have h0 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2 := Real.logb_le_logb_of_le (b := 2) one_lt_two h0 h
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2
  exact h2

/-- `1 ≤ log₂ x` for `x ≥ 2`. -/
theorem one_le_logb_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  have := logb_ge_of_ge_pow (m := 1) (ℓ := x) (by simpa using hx)
  simpa using this

end QLBArith

open QLBArith

/-- An admissible `ε` for `rate_exponent_le`: `8·C·K·a·rateEps ≤ γ`. -/
noncomputable def rateEps (C K a γ : ℝ) : ℝ := γ / (8 * (C * K * a + 1))

theorem rateEps_pos {C K a γ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hγ : 0 < γ) :
    0 < rateEps C K a γ := by
  unfold rateEps
  have : 0 ≤ C * K * a := by positivity
  positivity

theorem rateEps_spec {C K a γ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hγ : 0 < γ) :
    8 * (C * K * a * rateEps C K a γ) ≤ γ := by
  unfold rateEps
  have h0 : 0 ≤ C * K * a := by positivity
  have h1 : 0 < 8 * (C * K * a + 1) := by positivity
  have e : 8 * (C * K * a * (γ / (8 * (C * K * a + 1)))) = γ * (C * K * a / (C * K * a + 1)) := by
    field_simp
  rw [e]
  have : C * K * a / (C * K * a + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **√log cancellation.** With `8·C·K·a·ε ≤ γ`: for every `c₁ ≥ 0` there is `N` such that for all
`n ≥ N`, all reals `ℓ` with `n ≤ ℓ ≤ a·n` and all reals `G` with
`0 ≤ G ≤ K·ε·ℓ·√log₂ ℓ + c₁·n`, the exponent of `amplitude_TM_rate'` satisfies
`C·(G+2)/√log₂(G+2) ≤ (γ/2)·n`. -/
theorem rate_exponent_le {C K a γ ε : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (_ha : 0 ≤ a) (hγ : 0 < γ)
    (hε0 : 0 ≤ ε) (hε : 8 * (C * K * a * ε) ≤ γ) {c₁ : ℝ} (_hc₁ : 0 ≤ c₁) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ G : ℝ, (n : ℝ) ≤ ℓ → ℓ ≤ a * n → 0 ≤ G →
      G ≤ K * ε * ℓ * Real.sqrt (Real.logb 2 ℓ) + c₁ * n →
      C * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)) ≤ γ / 2 * n := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈8 * C * (c₁ + 2) / γ⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈4 * C ^ 2 * a / γ ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (T ^ 2) := ⟨_, rfl⟩
  refine ⟨P + R + 1, fun n hn ℓ G hnℓ hℓa hG0 hG => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by linarith
  -- logs of ℓ
  have hℓT : (2 : ℝ) ^ (T ^ 2) ≤ ℓ := by
    have : P ≤ n := by omega
    have : ((P : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    rw [hP] at this
    push_cast at this
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 ℓ := ⟨_, rfl⟩
  rw [← hL] at hG
  have hTL : ((T : ℝ)) ^ 2 ≤ L := by
    have := logb_ge_of_ge_pow hℓT
    rw [hL]; push_cast at this; exact this
  have hT1 : (1 : ℝ) ≤ T := by
    have : 1 ≤ T := by omega
    exact_mod_cast this
  have hL1 : 1 ≤ L := by nlinarith
  have hsL : (T : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hTL
  have hsL0 : 0 < Real.sqrt L := by linarith
  -- logs of x = G + 2
  obtain ⟨x, hx⟩ : ∃ x, x = G + 2 := ⟨_, rfl⟩
  rw [← hx]
  have hx2 : 2 ≤ x := by linarith
  obtain ⟨lx, hlx⟩ : ∃ lx, lx = Real.logb 2 x := ⟨_, rfl⟩
  rw [← hlx]
  have hlx1 : 1 ≤ lx := hlx ▸ one_le_logb_of_two_le hx2
  have hslx : 1 ≤ Real.sqrt lx := Real.one_le_sqrt.2 hlx1
  have hslx0 : 0 < Real.sqrt lx := by linarith
  have hCx : 0 ≤ C * x := by nlinarith
  rcases le_or_gt ℓ (x ^ 2) with hA | hB
  · -- many gates: √log₂ ℓ ≤ 2 √log₂ x, and the √log cancels
    have hℓ0 : 0 < ℓ := by linarith
    have hLlx : L ≤ 2 * lx := by
      have h2 := Real.logb_le_logb_of_le (b := 2) one_lt_two hℓ0 hA
      rw [Real.logb_pow] at h2
      rw [hL, hlx]; push_cast at h2; linarith
    have hsq : Real.sqrt L ≤ 2 * Real.sqrt lx := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt (show (0 : ℝ) ≤ lx by linarith)
      nlinarith
    -- C·x ≤ (γ/4)·n·√L
    have hc : C * (c₁ + 2) ≤ γ / 8 * Real.sqrt L := by
      have h1 : 8 * C * (c₁ + 2) / γ ≤ (T : ℝ) := by
        have := Nat.le_ceil (8 * C * (c₁ + 2) / γ)
        have e : (T : ℝ) = (⌈8 * C * (c₁ + 2) / γ⌉₊ : ℝ) + 1 := by rw [hT]; push_cast; ring
        linarith
      rw [div_le_iff₀ hγ] at h1
      nlinarith
    have hε' : C * K * ε * ℓ ≤ γ / 8 * n := by
      have h1 : C * K * ε * ℓ ≤ C * K * ε * (a * n) := by
        have : 0 ≤ C * K * ε := by positivity
        exact mul_le_mul_of_nonneg_left hℓa this
      have h2 : C * K * ε * (a * n) = (C * K * a * ε) * n := by ring
      have h3 : (C * K * a * ε) * n ≤ γ / 8 * n := mul_le_mul_of_nonneg_right (by linarith) hn0
      linarith
    have hCx' : C * x ≤ γ / 4 * n * Real.sqrt L := by
      have h1 : C * x ≤ C * K * ε * ℓ * Real.sqrt L + C * (c₁ + 2) * n := by
        have h2 : x ≤ K * ε * ℓ * Real.sqrt L + c₁ * n + 2 := by linarith
        have h3 : C * x ≤ C * (K * ε * ℓ * Real.sqrt L + c₁ * n + 2) := mul_le_mul_of_nonneg_left h2 hC
        have h4 : C * 2 ≤ C * 2 * n := by nlinarith
        nlinarith
      have h2 : C * K * ε * ℓ * Real.sqrt L ≤ γ / 8 * n * Real.sqrt L :=
        mul_le_mul_of_nonneg_right hε' hsL0.le
      have h3 : C * (c₁ + 2) * n ≤ γ / 8 * Real.sqrt L * n := mul_le_mul_of_nonneg_right hc hn0
      nlinarith
    rw [div_le_iff₀ hslx0]
    have h1 : γ / 4 * n * Real.sqrt L ≤ γ / 4 * n * (2 * Real.sqrt lx) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  · -- few gates: (G+2)² < ℓ ≤ a·n, so C·(G+2) ≤ (γ/2)·n
    have h1 : C * x / Real.sqrt lx ≤ C * x := div_le_self hCx hslx
    have hRn : 4 * C ^ 2 * a / γ ^ 2 ≤ n := by
      have := Nat.le_ceil (4 * C ^ 2 * a / γ ^ 2)
      have : (R : ℝ) ≤ n := by
        have : R ≤ n := by omega
        exact_mod_cast this
      rw [hR] at this
      linarith
    have hγ2 : 0 < γ ^ 2 := by positivity
    rw [div_le_iff₀ hγ2] at hRn
    have h2 : (C * x) ^ 2 ≤ (γ / 2 * n) ^ 2 := by
      have h3 : (C * x) ^ 2 = C ^ 2 * x ^ 2 := by ring
      have h4 : C ^ 2 * x ^ 2 ≤ C ^ 2 * (a * n) := by
        have : 0 ≤ C ^ 2 := sq_nonneg C
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h5 : C ^ 2 * (a * n) * 4 ≤ n * γ ^ 2 * n := by nlinarith
      nlinarith
    have h3 : C * x ≤ γ / 2 * n := by
      have h4 : 0 ≤ γ / 2 * n := by positivity
      nlinarith
    linarith

/-- The `ε` of `rate_exponent_le` exists before `c₁` is chosen. -/
theorem exists_rate_eps {C K a γ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c₁ : ℝ, 0 ≤ c₁ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ G : ℝ, (n : ℝ) ≤ ℓ → ℓ ≤ a * n → 0 ≤ G →
      G ≤ K * ε * ℓ * Real.sqrt (Real.logb 2 ℓ) + c₁ * n →
      C * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)) ≤ γ / 2 * n :=
  ⟨rateEps C K a γ, rateEps_pos hC hK ha hγ, fun _ hc₁ =>
    rate_exponent_le hC hK ha hγ (rateEps_pos hC hK ha hγ).le (rateEps_spec hC hK ha hγ) hc₁⟩

/-- `D · 2^{(γ/2)·n} ≤ 2^{γ·n}` once `(γ/2)·n ≥ D`. -/
theorem absorb_const {D γ : ℝ} (_hD : 0 ≤ D) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → D * (2 : ℝ) ^ (γ / 2 * n) ≤ (2 : ℝ) ^ (γ * n) := by
  refine ⟨⌈2 * D / γ⌉₊, fun n hn => ?_⟩
  have h1 : 2 * D / γ ≤ n := (Nat.ceil_le.1 hn)
  rw [div_le_iff₀ hγ] at h1
  have h2 : D ≤ γ / 2 * n := by linarith
  have h3 : D ≤ (2 : ℝ) ^ (γ / 2 * n) := h2.trans (le_two_rpow _ (by positivity))
  have e : (2 : ℝ) ^ (γ * n) = (2 : ℝ) ^ (γ / 2 * n) * (2 : ℝ) ^ (γ / 2 * n) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **The step bound of `amplitude_TM_rate'` is `≤ 2^{γ·n}`.** Same hypotheses as
`rate_exponent_le`. -/
theorem step_bound_le {C K a γ ε : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hε0 : 0 ≤ ε) (hε : 8 * (C * K * a * ε) ≤ γ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ G : ℝ, (n : ℝ) ≤ ℓ → ℓ ≤ a * n → 0 ≤ G →
      G ≤ K * ε * ℓ * Real.sqrt (Real.logb 2 ℓ) + c₁ * n →
      C * (2 : ℝ) ^ (C * (G + 2) / Real.sqrt (Real.logb 2 (G + 2))) ≤ (2 : ℝ) ^ (γ * n) := by
  obtain ⟨N₁, h₁⟩ := rate_exponent_le hC hK ha hγ hε0 hε hc₁
  obtain ⟨N₂, h₂⟩ := absorb_const hC hγ
  refine ⟨N₁ + N₂, fun n hn ℓ G hnℓ hℓa hG0 hG => ?_⟩
  have he := h₁ n (by omega) ℓ G hnℓ hℓa hG0 hG
  calc C * (2 : ℝ) ^ (C * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)))
      ≤ C * (2 : ℝ) ^ (γ / 2 * n) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two he) hC
    _ ≤ _ := h₂ n (by omega)

/-- The same for the floored step count, exactly as it appears in `amplitude_TM_rate'`
(with the constant `C : ℕ` cast to `ℝ`). -/
theorem floor_step_bound_le {C : ℕ} {K a γ ε : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hε0 : 0 ≤ ε) (hε : 8 * ((C : ℝ) * K * a * ε) ≤ γ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ G : ℝ, (n : ℝ) ≤ ℓ → ℓ ≤ a * n → 0 ≤ G →
      G ≤ K * ε * ℓ * Real.sqrt (Real.logb 2 ℓ) + c₁ * n →
      ((⌊(C : ℝ) * (2 : ℝ) ^ ((C : ℝ) * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)))⌋₊ : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (γ * n) := by
  obtain ⟨N, h⟩ := step_bound_le (Nat.cast_nonneg C) hK ha hγ hε0 hε hc₁
  refine ⟨N, fun n hn ℓ G hnℓ hℓa hG0 hG => ?_⟩
  exact (Nat.floor_le (by positivity)).trans (h n hn ℓ G hnℓ hℓa hG0 hG)

/-- `c·ℓ^{4/5} ≤ (γ/2)·n` for `ℓ ≤ a·n`, `a ≥ 1`, from some `N` on. -/
theorem guess_exponent_le {a c γ : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ a * n →
      c * ℓ ^ ((4 : ℝ) / 5) ≤ γ / 2 * n := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * c * a / γ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨⌈M ^ 5⌉₊ + 1, fun n hn ℓ hℓ0 hℓa => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hnM : M ^ 5 ≤ n := by
    have := Nat.le_ceil (M ^ 5)
    have : ((⌈M ^ 5⌉₊ : ℕ) : ℝ) ≤ n := by
      have : ⌈M ^ 5⌉₊ ≤ n := by omega
      exact_mod_cast this
    linarith
  -- n^{1/5} ≥ M
  have h15 : M ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (M ^ 5) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hnM (by norm_num)
    have e : (M ^ 5) ^ ((1 : ℝ) / 5) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
    linarith
  -- ℓ^{4/5} ≤ a · n^{4/5}
  have h45 : ℓ ^ ((4 : ℝ) / 5) ≤ a * (n : ℝ) ^ ((4 : ℝ) / 5) := by
    have h1 : ℓ ^ ((4 : ℝ) / 5) ≤ (a * n) ^ ((4 : ℝ) / 5) :=
      Real.rpow_le_rpow hℓ0 hℓa (by norm_num)
    rw [Real.mul_rpow (by linarith) hn0.le] at h1
    have h2 : a ^ ((4 : ℝ) / 5) ≤ a := by
      have := Real.rpow_le_rpow_of_exponent_le ha (show (4 : ℝ) / 5 ≤ 1 by norm_num)
      simpa using this
    have h3 : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 5) := by positivity
    nlinarith
  have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_add hn0]; norm_num
  have h3 : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 5) := by positivity
  have hcM : c * a = γ / 2 * M := by rw [hM]; field_simp
  calc c * ℓ ^ ((4 : ℝ) / 5) ≤ c * (a * (n : ℝ) ^ ((4 : ℝ) / 5)) := mul_le_mul_of_nonneg_left h45 hc
    _ = γ / 2 * M * (n : ℝ) ^ ((4 : ℝ) / 5) := by rw [← hcM]; ring
    _ ≤ γ / 2 * (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((4 : ℝ) / 5) := by
        have : 0 ≤ γ / 2 := by positivity
        gcongr
    _ = γ / 2 * n := by rw [mul_assoc, ← hsplit]

/-- **Total time `≤ 2^{γ·n}`**: the amplitude step plus a guess/build term `B · 2^{c·ℓ^{4/5}}`.
Hypotheses as in `rate_exponent_le`, with `a ≥ 1`. -/
theorem total_bound_le {C K a γ ε : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 1 ≤ a) (hγ : 0 < γ)
    (hε0 : 0 ≤ ε) (hε : 8 * (C * K * a * ε) ≤ γ) {c₁ B c : ℝ} (hc₁ : 0 ≤ c₁) (hB : 0 ≤ B)
    (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ G : ℝ, (n : ℝ) ≤ ℓ → ℓ ≤ a * n → 0 ≤ G →
      G ≤ K * ε * ℓ * Real.sqrt (Real.logb 2 ℓ) + c₁ * n →
      C * (2 : ℝ) ^ (C * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)))
        + B * (2 : ℝ) ^ (c * ℓ ^ ((4 : ℝ) / 5)) ≤ (2 : ℝ) ^ (γ * n) := by
  obtain ⟨N₁, h₁⟩ := rate_exponent_le hC hK (by linarith) hγ hε0 hε hc₁
  obtain ⟨N₂, h₂⟩ := guess_exponent_le ha hc hγ
  obtain ⟨N₃, h₃⟩ := absorb_const (add_nonneg hC hB) hγ
  refine ⟨N₁ + N₂ + N₃, fun n hn ℓ G hnℓ hℓa hG0 hG => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he := h₁ n (by omega) ℓ G hnℓ hℓa hG0 hG
  have hg := h₂ n (by omega) ℓ (by linarith) hℓa
  have hp : 0 ≤ (2 : ℝ) ^ (γ / 2 * n) := by positivity
  calc C * (2 : ℝ) ^ (C * (G + 2) / Real.sqrt (Real.logb 2 (G + 2)))
        + B * (2 : ℝ) ^ (c * ℓ ^ ((4 : ℝ) / 5))
      ≤ C * (2 : ℝ) ^ (γ / 2 * n) + B * (2 : ℝ) ^ (γ / 2 * n) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two he) hC)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hg) hB)
    _ = (C + B) * (2 : ℝ) ^ (γ / 2 * n) := by ring
    _ ≤ _ := h₃ n (by omega)

/-- **Side condition at the minimal gate count.** For `a ≥ 1`, `c ≥ 0` there is `N` such that for
all reals `ℓ ≥ N`, `G ≥ 2ℓ/a` and `L` with `log₂(L+2) ≤ c·ℓ^{4/5} + c`, the side condition
`log₂(L+2) ≤ (G+2)^{9/10}` of `amplitude_TM_rate'` holds. -/
theorem side_condition {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ ℓ : ℝ, (N : ℝ) ≤ ℓ → ∀ G L : ℝ, 2 * ℓ / a ≤ G →
      Real.logb 2 (L + 2) ≤ c * ℓ ^ ((4 : ℝ) / 5) + c →
      Real.logb 2 (L + 2) ≤ (G + 2) ^ ((9 : ℝ) / 10) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * c * a := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨⌈M ^ 10⌉₊ + 1, fun ℓ hℓ G L hG hL => ?_⟩
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ((⌈M ^ 10⌉₊ + 1 : ℕ) : ℝ) := by
      have : 1 ≤ ⌈M ^ 10⌉₊ + 1 := by omega
      exact_mod_cast this
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓM : M ^ 10 ≤ ℓ := by
    have := Nat.le_ceil (M ^ 10)
    push_cast at hℓ
    linarith
  have h110 : M ≤ ℓ ^ ((1 : ℝ) / 10) := by
    have h1 : (M ^ 10) ^ ((1 : ℝ) / 10) ≤ ℓ ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) hℓM (by norm_num)
    have e : (M ^ 10) ^ ((1 : ℝ) / 10) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
    linarith
  have h45 : 1 ≤ ℓ ^ ((4 : ℝ) / 5) := Real.one_le_rpow hℓ1 (by norm_num)
  -- (G+2)^{9/10} ≥ (ℓ/a)^{9/10} ≥ ℓ^{9/10}/a
  have hGl : ℓ / a ≤ G + 2 := by
    have : ℓ / a ≤ 2 * ℓ / a := by
      apply div_le_div_of_nonneg_right _ ha0.le; linarith
    linarith
  have h1 : (ℓ / a) ^ ((9 : ℝ) / 10) ≤ (G + 2) ^ ((9 : ℝ) / 10) :=
    Real.rpow_le_rpow (by positivity) hGl (by norm_num)
  have h2 : (ℓ / a) ^ ((9 : ℝ) / 10) = ℓ ^ ((9 : ℝ) / 10) / a ^ ((9 : ℝ) / 10) :=
    Real.div_rpow hℓ0.le ha0.le _
  have h3 : a ^ ((9 : ℝ) / 10) ≤ a := by
    have := Real.rpow_le_rpow_of_exponent_le ha (show (9 : ℝ) / 10 ≤ 1 by norm_num)
    simpa using this
  have h3' : 0 < a ^ ((9 : ℝ) / 10) := by positivity
  have h4 : ℓ ^ ((9 : ℝ) / 10) / a ≤ ℓ ^ ((9 : ℝ) / 10) / a ^ ((9 : ℝ) / 10) :=
    div_le_div_of_nonneg_left (by positivity) h3' h3
  have hsplit : ℓ ^ ((9 : ℝ) / 10) = ℓ ^ ((1 : ℝ) / 10) * ℓ ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_add hℓ0]; norm_num
  -- c·ℓ^{4/5} + c ≤ 2c·ℓ^{4/5} = (M/a)·ℓ^{4/5} ≤ ℓ^{9/10}/a
  have h5 : c * ℓ ^ ((4 : ℝ) / 5) + c ≤ ℓ ^ ((9 : ℝ) / 10) / a := by
    rw [le_div_iff₀ ha0, hsplit]
    have h6 : (c * ℓ ^ ((4 : ℝ) / 5) + c) * a ≤ M * ℓ ^ ((4 : ℝ) / 5) := by
      rw [hM]; nlinarith
    have h7 : M * ℓ ^ ((4 : ℝ) / 5) ≤ ℓ ^ ((1 : ℝ) / 10) * ℓ ^ ((4 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right h110 (by positivity)
    linarith
  linarith

/-- **Small-error copy count.** For `δ > 0`, `k = ⌈3/δ⌉₊` and `c ≥ 0` there is `N` such that for
all `n ≥ N`, all reals `ℓ ≥ n` and `u ≤ n + c·log₂ n`: `2^u · (2^{-δℓ})^k < (8^k)⁻¹`
(the completeness bound `Q ≤ 2^u·η₀^k` with `η₀ = 2^{-δℓ}` is below the threshold `8^{-k}`). -/
theorem small_error_copies {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ℓ u : ℝ, (n : ℝ) ≤ ℓ → u ≤ n + c * Real.logb 2 n →
      (2 : ℝ) ^ u * ((2 : ℝ) ^ (-(δ * ℓ))) ^ ⌈3 / δ⌉₊ < ((8 : ℝ) ^ ⌈3 / δ⌉₊)⁻¹ := by
  set k := ⌈3 / δ⌉₊ with hk
  refine ⟨⌈(8 * c) ^ 2⌉₊ + 6 * k + 1, fun n hn ℓ u hnℓ hu => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hkδ : 3 ≤ δ * k := by
    have := Nat.le_ceil (3 / δ)
    rw [← hk, div_le_iff₀ hδ] at this
    linarith
  have hk6 : 6 * (k : ℝ) + 1 ≤ n := by
    have : 6 * k + 1 ≤ n := by omega
    exact_mod_cast this
  -- c·log₂ n ≤ n/2
  have hlog : c * Real.logb 2 n ≤ n / 2 := by
    have hsn : 8 * c ≤ Real.sqrt n := by
      have h1 : (8 * c) ^ 2 ≤ (n : ℝ) := by
        have := Nat.le_ceil ((8 * c) ^ 2)
        have : ((⌈(8 * c) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by
          have : ⌈(8 * c) ^ 2⌉₊ ≤ n := by omega
          exact_mod_cast this
        linarith
      exact Real.le_sqrt_of_sq_le h1
    have hl : Real.log n ≤ 2 * Real.sqrt n := by
      have := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
      have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (1 / 2) ≤ 2 := by
        have := Real.exp_pos (1 / 2); nlinarith
      have h4 := Real.log_le_log (Real.exp_pos (1 / 2)) h3
      rwa [Real.log_exp] at h4
    have hlb : Real.logb 2 n ≤ 4 * Real.sqrt n := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      nlinarith
    have hsq := Real.sq_sqrt hn0.le
    have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have h1 : c * Real.logb 2 n ≤ c * (4 * Real.sqrt n) := mul_le_mul_of_nonneg_left hlb hc
    nlinarith
  -- exponent comparison: u - δℓk < -3k
  have hexp : u + (-(δ * ℓ)) * k < -(3 * (k : ℝ)) := by
    have h1 : 3 * (n : ℝ) ≤ δ * k * ℓ := by
      have : 0 ≤ (n : ℝ) := hn0.le
      nlinarith
    nlinarith
  have hL : (2 : ℝ) ^ u * ((2 : ℝ) ^ (-(δ * ℓ))) ^ k = (2 : ℝ) ^ (u + (-(δ * ℓ)) * k) := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add two_pos]
  have hR : ((8 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(3 * (k : ℝ))) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num)]
    norm_num
  rw [hL, hR]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp

end EthFollowup.Quantum
