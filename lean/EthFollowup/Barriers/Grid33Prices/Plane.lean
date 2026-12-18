import EthFollowup.Barriers.Grid33Prices.Model

noncomputable section
namespace CountingRoom.Tulsyan
open Real

def mark (a : ℝ) (i : Fin 3) := if i = 0 then -a else a

/-- Each coordinate uses the far side of the square if the wire crosses
that cut, and the offset c if both ends are on its positive side. -/
def terminal (a c : ℝ) (l : Legs Wire) : Pt :=
  (if (pairs (some l.1.1)).1.isSome then mark a (side true l) else c,
   if (pairs (some l.1.1)).2.isSome then mark a (side false l) else c)

theorem inside {a c : ℝ} (ha : 0 ≤ a) (hc : |c| ≤ a) (l : Legs Wire) :
    Box a (terminal a c l) := by
  have hm (i : Fin 3) : |mark a i| ≤ a := by
    unfold mark
    split <;> simp [abs_of_nonneg ha]
  unfold Box terminal
  constructor <;> dsimp only <;> split <;> first | exact hc | apply hm

def coeff : ℝ := 4 + 4 * √2

set_option maxHeartbeats 2000000 in
theorem lengths {a c : ℝ} (ha : 0 ≤ a) :
    (∑ e, d (terminal a c (e,false)) (terminal a c (e,true))) =
    4 * coeff * a := by
  have h₁ : √(4*a^2) = 2*a := by
    rw [show 4*a^2 = (2*a)^2 by ring, Real.sqrt_sq (by positivity)]
  have h₂ : √(8*a^2) = √2 * (2*a) := by
    rw [show 8*a^2 = 2*(4*a^2) by ring, Real.sqrt_mul (by norm_num), h₁]
  norm_num [Wire, Rect, Fintype.sum_prod_type, Fintype.sum_bool, terminal, mark,
    side, node, keep, pairs, pick, d, coeff]
  ring_nf
  rw [show a^2 * 8 = 8*a^2 by ring, show a^2 * 4 = 4*a^2 by ring, h₁,h₂]
  ring

def travel (a c : ℝ) :=
  16 * √((a-1)^2 + a^2) + 8 * √((a-1)^2 + c^2) + 8 * √(a^2 + (1-c)^2)

set_option maxHeartbeats 4000000 in
theorem transport (row : Bool) (a c : ℝ) :
    (∑ i, d (hubs 0 row i) (terminal a c i)) = travel a c := by
  cases row <;>
    norm_num [Legs, Wire, Rect, Fintype.sum_prod_type, Fintype.sum_bool, terminal, mark,
      hubs, hub, side, node, keep, pairs, pick, d, travel] <;> ring_nf

def radius (t : ℝ) := (t+1)/2
def offset (t : ℝ) := (radius t - 1)/t

theorem travel_eq {t : ℝ} (ht : 1 ≤ t) :
    travel (radius t) (offset t) = 2 * coeff * √(t^2+1) := by
  have ht' : 0 < t := by linarith
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₀ : 0 ≤ radius t - 1 := by unfold radius; linarith
  have hc : 0 ≤ offset t := div_nonneg h₀ ht'.le
  have h₁ : √((radius t-1)^2 + radius t^2) = √2 / 2 * √(t^2+1) := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    unfold radius
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*(t^2+1)) hs]
  have h₂ : √((radius t-1)^2 + offset t^2) = offset t * √(t^2+1) := by
    rw [show (radius t-1)^2 + offset t^2 = offset t^2 * (t^2+1) by
      unfold offset; field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have h₃ : √(radius t^2 + (1-offset t)^2) = radius t / t * √(t^2+1) := by
    have hr : 0 ≤ radius t := by unfold radius; positivity
    rw [show radius t^2 + (1-offset t)^2 = (radius t/t)^2 * (t^2+1) by
      unfold offset radius; field_simp; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  rw [travel, h₁, h₂, h₃]
  unfold offset radius coeff
  field_simp
  ring

theorem offset_ok {t : ℝ} (ht : 1 ≤ t) : |offset t| ≤ radius t := by
  have ht' : 0 < t := by linarith
  have hr : 1 ≤ radius t := by unfold radius; linarith
  rw [abs_of_nonneg (show 0 ≤ offset t from div_nonneg (by linarith) ht'.le)]
  apply (div_le_iff₀ ht').mpr
  nlinarith

/-- Scalar obstruction at N = 2. Here W is the terminal width and a, b
are the lengths of the sum and difference of the two unit hub directions,
ordered with the larger one first. The geometric reduction is given in the accompanying note. -/
theorem binary_gap {a b c W : ℝ} (h : a^2 + b^2 = 4) (hc : c = (a^2-b^2)/4)
    (hc₀ : 0 ≤ c) (hW : 2 ≤ W) :
    4 + 2*(a+b) - 4*(1-c)/(W+2) - W/2 + 1 < 9 := by
  have h₁ : 4 + 2*(a+b) - 4*(1-c)/(W+2) - W/2 + 1 ≤ 3 + c + 2*(a+b) := by
    rw [show 4 + 2*(a+b) - 4*(1-c)/(W+2) - W/2 + 1 =
        (5 + 2*(a+b) - W/2) - 4*(1-c)/(W+2) by ring, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ (by linarith : 0 < W+2)]
    nlinarith [mul_nonneg hc₀ (sub_nonneg.mpr hW)]
  exact h₁.trans_lt (by nlinarith [sq_nonneg (11*a-20), sq_nonneg (21*b-20)])

#print axioms binary_gap
end CountingRoom.Tulsyan
