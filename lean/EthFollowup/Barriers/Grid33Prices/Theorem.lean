import EthFollowup.Barriers.Grid33Prices.Polygon
import EthFollowup.Barriers.Grid33Prices.Plane

noncomputable section
namespace CountingRoom.Tulsyan
open Real

variable {A K I J : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Field K]
    [Fintype I] [Fintype J]

/-- The whole finite argument with a free square size. -/
theorem parametric (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K) {t : ℝ} (ht : 1 ≤ t) :
    coeff * bits A * (t+1-√(t^2+1)) - t ≤ logb 2 (↑(total R + total C) : ℝ) := by
  let a := Classical.arbitrary A
  have ha : 0 ≤ radius t := by unfold radius; linarith
  have decomp : freeze a (groupT R) + freeze a (groupT C) = matching Wire A K := by
    rw [← freeze_matching a]
    exact congrArg (freeze a) h
  have cost := add_le_add (group_bound 0 P a R) (group_bound 0 P a C)
  rw [← Nat.cast_add] at cost
  have hp := priceBound P (terminal (radius t) (offset t)) (hubs 0 true) (hubs 0 false)
    _ _ (show 1 ≤ t+1 by linarith) (boxShadow (by linarith) (inside ha (offset_ok ht))) (lengths ha)
    (transport true _ _).le (transport false _ _).le cost decomp
  rw [travel_eq ht] at hp
  unfold radius at hp
  linarith

/-- Choose the stationary point. The constraint t ≥ 1 holds for x ≥ 4. -/
theorem optimize {x s : ℝ} (hx : 4 ≤ x)
    (h : ∀ t : ℝ, 1 ≤ t → x * (t+1-√(t^2+1)) - t ≤ s) :
    x - √(2*x-1) ≤ s := by
  let y := √(2*x-1)
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hsq : y^2 = 2*x-1 := Real.sq_sqrt (by linarith)
  have ht : 1 ≤ (x-1)/y := (le_div_iff₀ hy).2 (by nlinarith)
  have hs : √(((x-1)/y)^2+1) = x/y := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    field_simp
    nlinarith
  have hp := h _ ht
  rw [hs] at hp
  change x - y ≤ s
  field_simp at hp
  apply (mul_le_mul_iff_left₀ hy).mp
  nlinarith

/-- Explicit finite lower bound on log₂ S, with no bound on the number of terms. -/
theorem grid (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K) :
    coeff * bits A - √(2 * (coeff * bits A) - 1) ≤ logb 2 (↑(total R + total C) : ℝ) := by
  have hn := Fintype.card_pos (α := A)
  by_cases he : Fintype.card A = 1
  · have ht : 0 ≤ logb 2 (↑(total R + total C) : ℝ) := by
      by_cases hz : total R + total C = 0
      · simp [hz]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
    simpa [bits, he] using (neg_nonpos.mpr (Real.sqrt_nonneg (-1))).trans ht
  have hb : 1 ≤ bits A := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_one]
    exact_mod_cast (show 2 ≤ Fintype.card A by omega)
  exact optimize (by unfold coeff; nlinarith [Real.sqrt_nonneg 2])
    (fun _ ht => parametric P R C h ht)

/-- A uniform threshold for every exponent below the limiting one. -/
theorem exponent (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K)
    {ε : ℝ} (he : 0 < ε) (h₁ : 1 ≤ bits A) (h₂ : (2 * coeff) / ε^2 ≤ bits A) :
    (coeff - ε) * bits A ≤ logb 2 (↑(total R + total C) : ℝ) := by
  have hg := grid P R C h
  have hε := (div_le_iff₀ (sq_pos_of_pos he)).mp h₂
  have hs : √(2 * (coeff * bits A) - 1) ≤ ε * bits A := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hε (show 0 ≤ bits A by linarith)]
  linarith

/-- Assuming Euclidean prices (`EP`), the ninth-power bound holds for alphabets with at least 28.854 bits. -/
theorem nineBits (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K) (hb : 28.854 ≤ bits A) :
    Fintype.card A ^ 9 ≤ total R + total C := by
  have hn := Fintype.card_pos (α := A)
  have hlog : 9 * bits A ≤ logb 2 (↑(total R + total C) : ℝ) := by
    linarith [polygon P R C h]
  have hpos : 0 < total R + total C := by
    by_contra! hn'
    rw [Nat.eq_zero_of_le_zero hn', Nat.cast_zero, Real.logb_zero] at hlog
    linarith
  have hpow := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < (↑(total R + total C) : ℝ))).mp hlog
  rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), bits,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
    show (9:ℝ) = ↑(9:ℕ) by norm_num, Real.rpow_natCast] at hpow
  exact_mod_cast hpow

set_option exponentiation.threshold 15000 in
theorem nine (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K) (large : 485200000 ≤ Fintype.card A) :
    Fintype.card A ^ 9 ≤ total R + total C := by
  have hn := Fintype.card_pos (α := A)
  have hp : (2:ℕ)^14427 ≤ Fintype.card A ^ 500 :=
    le_trans (show (2:ℕ)^14427 ≤ 485200000^500 by decide +kernel)
      (Nat.pow_le_pow_left large 500)
  have hlog : 14427 ≤ logb 2 ((Fintype.card A : ℝ)^500) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [show (14427:ℝ) = ↑(14427:ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hp
  rw [Real.logb_pow] at hlog
  apply nineBits P R C h
  unfold bits
  norm_num at hlog
  linarith

#print axioms rectangles
#print axioms grid
#print axioms exponent
#print axioms nine
end CountingRoom.Tulsyan
