import Mathlib

/-!
# Theorem A of the barrier paper, layer L1: the real arithmetic

Source: `research/sat3/q1-notes.md` §2.2 (Prop. 2.1, the rank-one edges, Theorem A) and
`research/sat3/paper-barriers/main.tex` §4 (`prop:generic`, `thm:A`).

The distance table of the placement (proved in `FiltDist.lean` / `FiltPlacement.lean`) is, for the
leg parameter `T > 0` and hub distance `δ = √2`:

* generic edge: `|x y| = 2T+1`, `|x h| = |y h'| = √(T²+½)`; saving `sGen T = 2T+1−2√(T²+½)`;
* rank-one edge, the assigned class: `|x y| = 2T`, `|x h| = |y h'| = √(T²−√2T+1)`;
  saving `sOne T = 2T − 2√(T²−√2T+1)`;
* rank-one edge, every other class: `|x p| = |y p'| = √(T²+1)`; saving `sZero T = 2T−2√(T²+1)`.

This file proves: the three savings increase to `1`, `√2`, `0` (they are strictly below their limits
for every finite `T`: `sGen T < 1`, `sOne T < √2`, `sZero T < 0`), with explicit rates; the value
formula `valA q g = (g−q)/(√2(g+1)) + 1/(g+1) = 1/√2 − ((q+1)/√2 − 1)/(g+1)`; `valA q g < 1/√2`;
`valA q g < √(g/(2(g+1)))` (the cap of Cor. 3.4) for `q ≥ 2`; `valA q g → 1/√2` as `g → ∞`; and the
limit of the per-merge value from the edge counts.
-/

namespace PortsLean.FiltA

open Real Filter Topology

/-- For `c ≥ 0`, `T > 0`: `√(T² + c) ≤ T + c/(2T)`. -/
lemma sqrt_sq_add_le {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) : √(T ^ 2 + c) ≤ T + c / (2 * T) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h : (T + c / (2 * T)) ^ 2 = T ^ 2 + c + (c / (2 * T)) ^ 2 := by
    field_simp; ring
  rw [h]; nlinarith [sq_nonneg (c / (2 * T))]

/-- For `c > 0`: `T < √(T² + c)`. -/
lemma lt_sqrt_sq_add {T c : ℝ} (hc : 0 < c) : T < √(T ^ 2 + c) := by
  have h0 : 0 ≤ T ^ 2 + c := by positivity
  have hr := Real.sq_sqrt h0
  have hr0 := Real.sqrt_nonneg (T ^ 2 + c)
  by_contra h; rw [not_lt] at h
  nlinarith

/-- Saving of a generic edge at leg parameter `T` (Prop. 2.1): `2T + 1 − 2√(T² + ½)`. -/
noncomputable def sGen (T : ℝ) : ℝ := 2 * T + 1 - 2 * √(T ^ 2 + 1 / 2)

/-- Saving of a rank-one edge in its assigned class: `2T − 2√(T² − √2·T + 1)`. -/
noncomputable def sOne (T : ℝ) : ℝ := 2 * T - 2 * √(T ^ 2 - √2 * T + 1)

/-- Saving of a rank-one edge in every other class: `2T − 2√(T² + 1)`. -/
noncomputable def sZero (T : ℝ) : ℝ := 2 * T - 2 * √(T ^ 2 + 1)

lemma sGen_lt_one (T : ℝ) : sGen T < 1 := by
  unfold sGen; have := lt_sqrt_sq_add (T := T) (c := 1 / 2) (by norm_num); linarith

/-- The rate of Prop. 2.1: `s ≥ 1 − 1/(2T)`. -/
lemma sGen_ge {T : ℝ} (hT : 0 < T) : 1 - 1 / (2 * T) ≤ sGen T := by
  unfold sGen
  have := sqrt_sq_add_le hT (c := 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) / (2 * T) = 1 / (2 * T) / 2 := by field_simp
  rw [e] at this; linarith

lemma sZero_neg (T : ℝ) : sZero T < 0 := by
  unfold sZero; have := lt_sqrt_sq_add (T := T) (c := 1) (by norm_num); linarith

lemma sZero_ge {T : ℝ} (hT : 0 < T) : -(1 / T) ≤ sZero T := by
  unfold sZero
  have := sqrt_sq_add_le hT (c := 1) (by norm_num)
  have e : (1 : ℝ) / (2 * T) = 1 / T / 2 := by field_simp
  rw [e] at this; linarith

/-- `sOne T = sGen (T − √2/2) + √2 − 1`: the rank-one saving is a shifted generic saving. -/
lemma sOne_eq (T : ℝ) : sOne T = sGen (T - √2 / 2) + √2 - 1 := by
  unfold sOne sGen
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (T - √2 / 2) ^ 2 + 1 / 2 = T ^ 2 - √2 * T + 1 := by nlinarith
  rw [e]; ring

lemma sOne_lt (T : ℝ) : sOne T < √2 := by
  rw [sOne_eq]; have := sGen_lt_one (T - √2 / 2); linarith

lemma tendsto_inv_two_mul : Tendsto (fun T : ℝ => 1 / (2 * T)) atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => (2 * T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  simpa [one_div] using this

/-- `sGen T → 1 = δ/√2` (Prop. 2.1). -/
theorem tendsto_sGen : Tendsto sGen atTop (𝓝 1) := by
  have hlow : Tendsto (fun T : ℝ => 1 - 1 / (2 * T)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_inv_two_mul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT using sGen_ge hT
  · exact Eventually.of_forall fun T => (sGen_lt_one T).le

/-- `sOne T → √2 = δ` (the assigned class of a rank-one edge). -/
theorem tendsto_sOne : Tendsto sOne atTop (𝓝 √2) := by
  have h1 : Tendsto (fun T : ℝ => T - √2 / 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h2 := (tendsto_sGen.comp h1).add_const (√2 - 1)
  have e : (fun T => sGen (T - √2 / 2) + (√2 - 1)) = sOne := by
    funext T; rw [sOne_eq]; ring
  simpa [Function.comp_def, e] using h2

/-- `sZero T → 0` (the other classes of a rank-one edge). -/
theorem tendsto_sZero : Tendsto sZero atTop (𝓝 0) := by
  have hlow : Tendsto (fun T : ℝ => -(1 / T)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT using sZero_ge hT
  · exact Eventually.of_forall fun T => (sZero_neg T).le

/-- The value of Theorem A: `(g − q)/(√2 (g+1)) + 1/(g+1)`. -/
noncomputable def valA (q g : ℝ) : ℝ := (g - q) / (√2 * (g + 1)) + 1 / (g + 1)

/-- The second form in the paper: `1/√2 − ((q+1)/√2 − 1)/(g+1)`. -/
theorem valA_eq {q g : ℝ} (hg : g + 1 ≠ 0) :
    valA q g = 1 / √2 - ((q + 1) / √2 - 1) / (g + 1) := by
  unfold valA
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- For every finite `g` the value is strictly below `1/√2` (any `q ≥ 1`). -/
theorem valA_lt {q g : ℝ} (hq : 1 ≤ q) (hg : 0 < g + 1) : valA q g < 1 / √2 := by
  rw [valA_eq hg.ne']
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 < 2 := by
    have : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have : 0 < (q + 1) / √2 - 1 := by
    rw [sub_pos, lt_div_iff₀ h2]; linarith
  have : 0 < ((q + 1) / √2 - 1) / (g + 1) := div_pos this hg
  linarith

/-- Consistency with the cap of Cor. 3.4: for `q ≥ 2` and `g > 0` the value is below
`√(g/(2(g+1)))`. -/
theorem valA_lt_cap {q g : ℝ} (hq : 2 ≤ q) (hg : 0 < g) : valA q g < √(g / (2 * (g + 1))) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : √2 < 2 := by nlinarith
  have hv : valA q g = (g - q + √2) / (√2 * (g + 1)) := by
    unfold valA; field_simp
  have hcap : 0 < √(g / (2 * (g + 1))) := Real.sqrt_pos.mpr (by positivity)
  rw [hv]
  by_cases hneg : g - q + √2 ≤ 0
  · have : (g - q + √2) / (√2 * (g + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  · rw [not_le] at hneg
    apply Real.lt_sqrt_of_sq_lt
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have e : (√2 * (g + 1)) ^ 2 = 2 * (g + 1) ^ 2 := by rw [mul_pow, h2sq]
    rw [e]
    have hlt : g - q + √2 < g := by linarith
    have key : (g - q + √2) ^ 2 < g * (g + 1) := by nlinarith
    nlinarith [mul_pos hg (by linarith : (0:ℝ) < g + 1)]

/-- `valA q g → 1/√2` as `g → ∞` (fixed `q`). -/
theorem tendsto_valA (q : ℝ) : Tendsto (fun g : ℝ => valA q g) atTop (𝓝 (1 / √2)) := by
  have h1 : Tendsto (fun g : ℝ => ((q + 1) / √2 - 1) / (g + 1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h2 : Tendsto (fun g : ℝ => 1 / √2 - ((q + 1) / √2 - 1) / (g + 1)) atTop (𝓝 (1 / √2)) := by
    simpa using (tendsto_const_nhds (x := 1 / √2)).sub h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with g hg
  rw [valA_eq (by linarith : g + 1 ≠ 0)]

/-- On the nets of `F_q^m`: `valA q (q^m) → 1/√2` as `m → ∞`, for `q ≥ 2`. -/
theorem tendsto_valA_pow {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun m : ℕ => valA q ((q : ℝ) ^ m)) atTop (𝓝 (1 / √2)) :=
  (tendsto_valA q).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < q)))

/-- The limit of the per-merge value from the edge counts. With `g² · (g−1)(g−q)` ordered generic
pairs (saving `→ 1`), `g² · n₁` ordered rank-one pairs assigned to the merge (saving `→ √2`), the
rest with saving `→ 0`, hub distance `√2` and `g²(g²−1)` ordered pairs in all, the limit value is
`((g−1)(g−q) + √2 n₁)/(√2 (g²−1))`. If `n₁ ≥ g − 1` this is at least `valA q g`. -/
theorem valA_le_limit {q g n₁ : ℝ} (hg : 1 < g) (hn : g - 1 ≤ n₁) :
    valA q g ≤ ((g - 1) * (g - q) * 1 + n₁ * √2) / (√2 * (g ^ 2 - 1)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hv : valA q g = ((g - 1) * (g - q) * 1 + (g - 1) * √2) / (√2 * (g ^ 2 - 1)) := by
    unfold valA
    have h1 : g - 1 ≠ 0 := by linarith
    have h3 : g + 1 ≠ 0 := by linarith
    have h4 : g ^ 2 - 1 = (g - 1) * (g + 1) := by ring
    rw [h4]; field_simp
  rw [hv]
  apply div_le_div_of_nonneg_right _ (by nlinarith [mul_pos h2 (by nlinarith : (0:ℝ) < g ^ 2 - 1)])
  nlinarith

/-- Equality case of `valA_le_limit`: with exactly `n₁ = g − 1` the limit *is* `valA q g`. -/
theorem valA_eq_limit {q g : ℝ} (hg : 1 < g) :
    valA q g = ((g - 1) * (g - q) * 1 + (g - 1) * √2) / (√2 * (g ^ 2 - 1)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  unfold valA
  have h1 : g - 1 ≠ 0 := by linarith
  have h3 : g + 1 ≠ 0 := by linarith
  have h4 : g ^ 2 - 1 = (g - 1) * (g + 1) := by ring
  rw [h4]; field_simp

end PortsLean.FiltA
