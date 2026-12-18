import EthFollowup.Barriers.Grid33Prices.Model

/-! Rational certificate for smaller alphabets. The indices 0 through 7
are in tour order, starting in the lower left. -/
noncomputable section
namespace CountingRoom.Tulsyan
open Real
namespace Polygon

def vertex : Fin 8 → Pt
  | 0 => (-7.734, -7.734)
  | 1 => (0.891, -5.665)
  | 2 => (5.307, -4.55)
  | 3 => (2.747, 0.947)
  | 4 => (2.021, 2.021)
  | 5 => (0.947, 2.747)
  | 6 => (-4.55, 5.307)
  | 7 => (-5.665, 0.891)

def site (l : Legs Wire) : Fin 8 :=
  if l.1.1.1 then
    if side true l = 0 then (if side false l = 0 then 0 else 6)
    else (if side false l = 0 then 2 else 4)
  else if l.1.1.2.1 then (if side true l = 0 then 7 else 3)
  else (if side false l = 0 then 1 else 5)

def place (l : Legs Wire) := vertex (site l)

set_option maxHeartbeats 2000000

theorem tour : Shadow place 10.39226 := by
  refine tourShadow vertex (fun i => ⟨site i, rfl⟩) ?_
  have h1 : √(78.671386:ℝ) ≤ 8.8696891716 := by rw [Real.sqrt_le_iff]; norm_num
  have h2 : √(20.744281:ℝ) ≤ 4.5545890046 := by rw [Real.sqrt_le_iff]; norm_num
  have h3 : √(36.770609:ℝ) ≤ 6.06387739 := by rw [Real.sqrt_le_iff]; norm_num
  have h4 : √(1.680552:ℝ) ≤ 1.2963610609 := by rw [Real.sqrt_le_iff]; norm_num
  norm_num [Fin.sum_univ_succ, vertex, d] at *
  linarith

theorem wires :
    178.2397167272 ≤ ∑ e, d (place (e,false)) (place (e,true)) := by
  have h1 : 13.7956533009 ≤ √(190.32005:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : 13.9399030843 ≤ √(194.320898:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3 : 8.4121863983 ≤ √(70.76488:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  norm_num [Wire, Rect, Fintype.sum_prod_type, Fintype.sum_bool, place, site, vertex,
    side, node, keep, pairs, pick, d] at *
  linarith

theorem spokes (row : Bool) :
    (∑ i, d (hubs 0.876 row i) (place i)) ≤ 159.588675798 := by
  have h1 : √(2.353466:ℝ) ≤ 1.5341010397 := by rw [Real.sqrt_le_iff]; norm_num
  have h2 : √(119.478856:ℝ) ≤ 10.9306384078 := by rw [Real.sqrt_le_iff]; norm_num
  have h3 : √(47.991725:ℝ) ≤ 6.9276060079 := by rw [Real.sqrt_le_iff]; norm_num
  have h4 : √(32.236261:ℝ) ≤ 5.6776985655 := by rw [Real.sqrt_le_iff]; norm_num
  have h5 : √(3.05705:ℝ) ≤ 1.7484421638 := by rw [Real.sqrt_le_iff]; norm_num
  have h6 : √(21.76245:ℝ) ≤ 4.6650241157 := by rw [Real.sqrt_le_iff]; norm_num
  have h7 : √(3.50345:ℝ) ≤ 1.8717505176 := by rw [Real.sqrt_le_iff]; norm_num
  have h8 : √(42.796562:ℝ) ≤ 6.5419081315 := by rw [Real.sqrt_le_iff]; norm_num
  cases row <;>
    norm_num [Legs, Wire, Rect, Fintype.sum_prod_type, Fintype.sum_bool, place, site, vertex,
      hubs, hub, side, node, keep, pairs, pick, d] at * <;> linarith

end Polygon
variable {A K I J : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Field K]
    [Fintype I] [Fintype J]

theorem polygon (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K)
    (h : groupT R + groupT C = matching Full A K) :
    9.32552 * bits A - 9.39226 ≤ logb 2 (↑(total R + total C) : ℝ) := by
  let a := Classical.arbitrary A
  have decomp : freeze a (groupT R) + freeze a (groupT C) = matching Wire A K := by
    rw [← freeze_matching a]
    exact congrArg (freeze a) h
  have cost := add_le_add (group_bound 0.876 P a R) (group_bound 0.876 P a C)
  rw [← Nat.cast_add] at cost
  have hp := priceBound P Polygon.place (hubs 0.876 true) (hubs 0.876 false)
    _ _ (show (1:ℝ) ≤ 10.39226 by norm_num) Polygon.tour rfl
    (Polygon.spokes true) (Polygon.spokes false) cost decomp
  have hb : 0 ≤ bits A :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := A))
  linarith [mul_le_mul_of_nonneg_right Polygon.wires hb]

#print axioms polygon
end CountingRoom.Tulsyan
