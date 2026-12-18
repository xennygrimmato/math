import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Euclidean prices from §§1–2 of the 10 December 2026 revision cited in the grid note.
We use F = 2^(H/2), including F(0)=0. No grid or network inequality
is part of the interface. Coordinates use the Euclidean metric, not the
default product metric on ℝ × ℝ. -/
noncomputable section
namespace CountingRoom.Tulsyan
open Real

abbrev Pt := ℝ × ℝ
def d (u v : Pt) := √((u.1-v.1)^2 + (u.2-v.2)^2)
def Box (a : ℝ) (p : Pt) := |p.1| ≤ a ∧ |p.2| ≤ a
abbrev Legs (E : Type) := E × Bool
abbrev ArrayT (E A K : Type) := (Legs E → A) → K
abbrev bits (A : Type) [Fintype A] := logb 2 (Fintype.card A)
variable {E A K : Type} [Fintype E] [Fintype A] [DecidableEq A] [Field K]

def matching (E A K : Type) [Fintype E] [DecidableEq A] [Field K] : ArrayT E A K :=
  fun x => ∏ e, if x (e,false) = x (e,true) then 1 else 0

def LocalAt (p : Legs E → Pt) (u : Pt) (f : ArrayT E A K) :=
  ∀ x y, (∀ i, p i = u → x i = y i) → f x = f y

def project (g x : Pt) := g.1*x.1 + g.2*x.2

/-- A pointwise majorant for twice the projection range. Under Gaussian
averaging (normalized so a segment costs its length) this gives W ≤ 2b. -/
def Shadow (p : Legs E → Pt) (b : ℝ) :=
  ∃ (n : ℕ) (u v : Fin n → Pt), (∑ k, d (u k) (v k)) ≤ 4*b ∧
    ∀ g i j, 2*(project g (p i) - project g (p j)) ≤
      ∑ k, |project g (u k) - project g (v k)|

omit [Fintype E] in
theorem boxShadow {p : Legs E → Pt} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i, Box (b/2) (p i)) : Shadow p b := by
  refine ⟨2, (fun k => if k = 0 then (2*b,0) else (0,2*b)), fun _ => (0,0), ?_, ?_⟩
  · simp [Fin.sum_univ_two, d, Real.sqrt_sq (by positivity : 0 ≤ 2*b)]
    linarith
  · intro g i j
    have h (k : Legs E) : |project g (p k)| ≤ |g.1| * (b/2) + |g.2| * (b/2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hp k).1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hp k).2 (abs_nonneg _))
    have ha := (abs_le.mp (h i)).2
    have hc := (abs_le.mp (h j)).1
    simp [Fin.sum_univ_two, project, abs_mul, abs_of_nonneg hb] at *
    linarith

private theorem variation (f : ℕ → ℝ) {n i j : ℕ} (h : f n = f 0)
    (hi : i ≤ j) (hj : j ≤ n) :
    2*(f j-f i) ≤ ∑ k ∈ Finset.range n, |f (k+1)-f k| := by
  have sub : Finset.Ico i j ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hj)
  calc
    _ = ∑ k ∈ Finset.Ico i j, 2*(f (k+1)-f k) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_sub f hi]
    _ ≤ ∑ k ∈ Finset.Ico i j, (|f (k+1)-f k| + (f (k+1)-f k)) := by
      apply Finset.sum_le_sum
      intro k _
      linarith [le_abs_self (f (k+1)-f k)]
    _ ≤ ∑ k ∈ Finset.range n, (|f (k+1)-f k| + (f (k+1)-f k)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro k _ _
      linarith [neg_le_abs (f (k+1)-f k)]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub, h, sub_self, add_zero]

open scoped Fin.NatCast in
omit [Fintype E] in
theorem tourShadow {p : Legs E → Pt} {b : ℝ} {n : ℕ} [NeZero n] (v : Fin n → Pt)
    (hp : ∀ i, ∃ j, p i = v j) (ht : (∑ j, d (v j) (v (j+1))) ≤ 4*b) :
    Shadow p b := by
  refine ⟨n, fun k => v (k+1), v, ?_, ?_⟩
  · exact le_trans (Finset.sum_le_sum fun k _ => le_of_eq (by
      dsimp [d]; congr 1; ring)) ht
  intro g a c
  obtain ⟨i,hi⟩ := hp a
  obtain ⟨j,hj⟩ := hp c
  rw [hi,hj]
  let f (k : ℕ) := project g (v (Nat.cast k : Fin n))
  have he : f n = f 0 := by simp [f]
  rcases le_total j.val i.val with h|h
  · have H := variation f he h i.isLt.le
    rw [Finset.sum_range] at H
    simpa [f] using H
  · have H := variation (fun k => -f k) (congrArg Neg.neg he) h j.isLt.le
    rw [Finset.sum_range] at H
    simp only [neg_sub_neg] at H
    simp_rw [abs_sub_comm (f _) (f (_+1))] at H
    simpa [f] using H

structure EP (E A K : Type) [Fintype E] [Fintype A] [DecidableEq A] [Field K] where
  F : (Legs E → Pt) → ArrayT E A K → ℝ
  nn : ∀ p T, 0 ≤ F p T
  zero : ∀ p, F p 0 = 0
  wires : ∀ p, F p (matching E A K) =
    (2:ℝ) ^ ((∑ e, d (p (e,false)) (p (e,true))) * bits A / 2)
  move : ∀ p q T, F q T ≤ F p T *
    (2:ℝ) ^ ((∑ i, d (p i) (q i)) * bits A / 2)
  pure : ∀ p u v f g, d u v = 2 → LocalAt p u f → LocalAt p v g → F p (f*g) ≤ 1
  add : ∀ p (b : ℝ), 0 < b → Shadow p b →
    ∀ T U, F p (T + U) ^ b⁻¹ ≤ F p T ^ b⁻¹ + F p U ^ b⁻¹

theorem EP.segment (P : EP E A K) (p : Legs E → Pt) (u v : Pt)
    (hd : d u v = 2) (hp : ∀ i, p i = u ∨ p i = v) (T U : ArrayT E A K) :
    P.F p (T+U) ≤ P.F p T + P.F p U := by
  have hw : Shadow p 1 := by
    refine ⟨2, fun _ => u, fun _ => v, ?_, ?_⟩
    · norm_num [hd]
    intro g i j
    rw [Fin.sum_univ_two]
    have h := abs_le.mp (le_refl |project g u - project g v|)
    rcases hp i with hi|hi <;> rcases hp j with hj|hj <;> rw [hi,hj] <;> linarith
  simpa using P.add p 1 one_pos hw T U

theorem segSum (P : EP E A K) (p : Legs E → Pt) (u v : Pt)
    (hu : d u v = 2) (hp : ∀ i, p i = u ∨ p i = v)
    {I : Type} (T : I → ArrayT E A K) (s : Finset I)
    (h : ∀ i, P.F p (T i) ≤ 1) :
    P.F p (∑ i ∈ s, T i) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [P.segment p u v hu hp (T i) (∑ j ∈ s, T j), h i]

/-- Keep the factor of two saved by charging both orientations jointly. -/
theorem combine {b x y z : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : z ^ b⁻¹ ≤ x ^ b⁻¹ + y ^ b⁻¹) :
    z ≤ (2:ℝ) ^ (b-1) * (x+y) := by
  have hb' : 0 < b := by linarith
  have h := (Real.concaveOn_rpow (inv_nonneg.mpr hb'.le) (inv_le_one_of_one_le₀ hb)).2
    (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hm : z ^ b⁻¹ ≤ 2 * ((x+y)/2) ^ b⁻¹ := by
    rw [show (x+y)/2 = 1/2*x+1/2*y by ring]
    linarith
  have h' := Real.rpow_le_rpow (by positivity) hm hb'.le
  rw [Real.rpow_inv_rpow hz hb'.ne', Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_inv_rpow (by positivity) hb'.ne'] at h'
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  linarith

theorem priceBound (P : EP E A K) (p q r : Legs E → Pt) (T U : ArrayT E A K)
    {b w m S : ℝ} (hb : 1 ≤ b) (hp : Shadow p b)
    (hw : ∑ e, d (p (e,false)) (p (e,true)) = w)
    (hq : ∑ i, d (q i) (p i) ≤ m) (hr : ∑ i, d (r i) (p i) ≤ m)
    (cost : P.F q T + P.F r U ≤ S) (decomp : T + U = matching E A K) :
    (w-m) * bits A / 2 - (b-1) ≤ logb 2 S := by
  have h := combine hb (P.nn p T) (P.nn p U) (P.nn p (T+U))
    (P.add p b (by linarith) hp T U)
  rw [decomp, P.wires, hw] at h
  have h₁ := P.move q p T
  have h₂ := P.move r p U
  have mono {s : ℝ} (hs : s ≤ m) :
      (2:ℝ)^(s * bits A / 2) ≤ 2^(m * bits A / 2) := by
    have hn : 0 ≤ bits A := by
      by_cases h : Fintype.card A = 0
      · simp [bits, h]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn) (by norm_num))
  replace h₁ := h₁.trans (mul_le_mul_of_nonneg_left (mono hq) (P.nn _ _))
  replace h₂ := h₂.trans (mul_le_mul_of_nonneg_left (mono hr) (P.nn _ _))
  have h₃ : P.F p T + P.F p U ≤ S * 2^(m * bits A / 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right cost (by positivity))
    rw [add_mul]
    exact add_le_add h₁ h₂
  have h₄ := h.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hs : 0 < S := by
    by_contra! he
    exact (not_lt_of_ge (h₄.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg he (by positivity))))) (by positivity)
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hs).mpr
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by positivity),
    show (w-m)*bits A/2 = w*bits A/2-m*bits A/2 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by positivity)]
  exact h₄.trans_eq (by ring)
end CountingRoom.Tulsyan
