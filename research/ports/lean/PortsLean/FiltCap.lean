import PortsLean.Bimedian
import PortsLean.FiltPlacement

/-!
# The two-merge cap (Theorem 3.2 / `thm:cap2`) and the cap on `p`-nets (Cor. 3.4 / `cor:cap`)

Source: `research/sat3/paper-barriers/main.tex` §3 (`thm:cap2`, `cor:cap`), `research/sat3/notes.md`
§3.

Setting as in `Bimedian.lean`: a `PseudoMetricSpace X` with an interpolation map `γ` satisfying the
weighted CN inequality against every point (`IsCNInterp γ`; every CAT(0) space has one). Placements
and their value are those of `FiltPlacement.lean` (`Config`, `Placement`, `bval`, `value`).

* `BalancedPair c k l`: the paper's Definition 2.1 for the two merges `k`, `l`, in the equivalent form
  "the number of ordered edges `(y, z)` with `y ∈ G`, `z ∈ G'` equals the number of ordered edges
  `(n, n')` with `n ∈ G ∩ G'`" (the latter is `Σ_{n ∈ G ∩ G'} deg n`).
* `cap_two` (**Theorem 3.2**): for a balanced pair of merges and every placement in `X` with
  `δ_k, δ_l > 0`: `b_k + b_l ≤ √(E (E_k + E_l))`.
* `net_balanced`, `net_crossCount`: the full level of a `p`-net is balanced for every pair of
  merges, and `E_× = E g/(g+1)` edges cross each merge.
* `cap_net` (**Cor. 3.4**): every placement of the full level of the net `𝒩(q,m,P)`, `p ≥ 2`, in `X`
  has value `≤ √(g/(2(g+1)))`.
* `cap_balanced_crossing`: a balanced, fully crossing configuration has value `≤ 1/√2`.
-/

namespace PortsLean.FiltA

open PortsLean.Bimedian Matrix

open Classical

section General

variable {X : Type*} [PseudoMetricSpace X]

/-- From (CN_t): `|z, γ_t(x,y)| ≤ (1−t)|z x| + t|z y|`. -/
lemma dist_le_of_CN {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y m z : X} (h : CN t x y m z) :
    dist z m ≤ (1 - t) * dist z x + t * dist z y := by
  unfold CN at h
  have hc : |dist z x - dist z y| ≤ dist x y := by
    rw [dist_comm z x, dist_comm z y]; exact abs_dist_sub_le x y z
  have hsq : (dist z x - dist z y) ^ 2 ≤ dist x y ^ 2 :=
    sq_le_sq' (by linarith [(abs_le.mp hc).1]) (abs_le.mp hc).2
  have ht : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have key : dist z m ^ 2 ≤ ((1 - t) * dist z x + t * dist z y) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq ht]
  have h0 : 0 ≤ (1 - t) * dist z x + t * dist z y :=
    add_nonneg (mul_nonneg (by linarith) dist_nonneg) (mul_nonneg ht0 dist_nonneg)
  exact (sq_le_sq₀ dist_nonneg h0).mp key

/-- One edge: with `β = γ_t(o₁,o₂)` at one end and `β' = γ_t(o₁',o₂')` at the other, the weighted
saving is at most `|β β'|`. -/
lemma edge_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x y o₁ o₂ o₁' o₂' β β' : X}
    (hβ : CN t o₁ o₂ β x) (hβ' : CN t o₁' o₂' β' y) :
    (1 - t) * (dist x y - dist x o₁ - dist y o₁') + t * (dist x y - dist x o₂ - dist y o₂')
      ≤ dist β β' := by
  have h1 := dist_le_of_CN ht0 ht1 hβ
  have h2 := dist_le_of_CN ht0 ht1 hβ'
  have h3 := dist_triangle4 x β β' y
  rw [dist_comm β' y] at h3
  linarith

/-- Two applications of (CN_t): the squared distance of the two interpolated hubs. -/
lemma beta_sq_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {o₁ o₂ o₁' o₂' β β' : X}
    (h1 : CN t o₁' o₂' β' β) (h2 : CN t o₁ o₂ β o₁') (h3 : CN t o₁ o₂ β o₂') :
    dist β β' ^ 2 ≤ (1 - t) ^ 2 * dist o₁ o₁' ^ 2 + t ^ 2 * dist o₂ o₂' ^ 2
      + t * (1 - t) * (dist o₁ o₂' ^ 2 + dist o₂ o₁' ^ 2 - dist o₁ o₂ ^ 2 - dist o₁' o₂' ^ 2) := by
  unfold CN at h1 h2 h3
  rw [dist_comm o₁' β, dist_comm o₁' o₁, dist_comm o₁' o₂] at h2
  rw [dist_comm o₂' β, dist_comm o₂' o₁, dist_comm o₂' o₂] at h3
  have e2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - t)
  have e3 := mul_le_mul_of_nonneg_left h3 ht0
  nlinarith

/-- The final arithmetic of Theorem 3.2 (Cauchy–Schwarz already applied in `hD`). -/
lemma cap_arith {A B D Q M Xk Xl δk δl : ℝ} (hδk : 0 < δk) (hδl : 0 < δl)
    (h1 : δl * A + δk * B ≤ (δk + δl) * D) (hD : D ^ 2 ≤ M * Q) (hM : 0 ≤ M)
    (hQ : Q * (δk + δl) ^ 2 ≤ (δk * δl) ^ 2 * (Xk + Xl)) :
    A / 2 / δk + B / 2 / δl ≤ √(M / 2 * (Xk / 2 + Xl / 2)) := by
  have hW : A / 2 / δk + B / 2 / δl = (δl * A + δk * B) / (2 * δk * δl) := by
    field_simp
  rw [hW]
  by_cases hneg : (δl * A + δk * B) / (2 * δk * δl) ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · rw [not_le] at hneg
    have hN : 0 < δl * A + δk * B := by
      by_contra h; rw [not_lt] at h
      exact absurd (div_nonpos_of_nonpos_of_nonneg h (by positivity)) (not_le.mpr hneg)
    rw [Real.le_sqrt' hneg, div_pow, div_le_iff₀ (by positivity)]
    have s1 : (δl * A + δk * B) ^ 2 ≤ ((δk + δl) * D) ^ 2 := pow_le_pow_left₀ hN.le h1 2
    have s2 : ((δk + δl) * D) ^ 2 ≤ (δk + δl) ^ 2 * (M * Q) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    have s3 : (δk + δl) ^ 2 * (M * Q) ≤ M * ((δk * δl) ^ 2 * (Xk + Xl)) := by
      have := mul_le_mul_of_nonneg_left hQ hM
      linarith
    calc (δl * A + δk * B) ^ 2 ≤ M * ((δk * δl) ^ 2 * (Xk + Xl)) := s1.trans (s2.trans s3)
      _ = M / 2 * (Xk / 2 + Xl / 2) * (2 * δk * δl) ^ 2 := by ring

end General

/-! ## Balance, crossing edges, and Theorem 3.2 -/

section Cap

variable {N P G X : Type*} [PseudoMetricSpace X]

/-- The pair of merges `k`, `l` is balanced (paper Def. 2.1): for all groups `g` of `k` and `g'` of
`l`, the number of ordered edges `(y, z)` with `y ∈ g`, `z ∈ g'` equals the number of ordered edges
`(n, n')` with `n ∈ g ∩ g'`, i.e. `Σ_{n ∈ g ∩ g'} deg n`. -/
def BalancedPair (c : Config N P G) (k l : P) : Prop :=
  ∀ g g' : G, (c.E.filter fun e => c.cls k e.1 = g ∧ c.cls l e.2 = g').card
    = (c.E.filter fun e => c.cls k e.1 = g ∧ c.cls l e.1 = g').card

/-- The second count in `BalancedPair` is the paper's `Σ_{n ∈ g ∩ g'} deg n`, where `deg n` is the
number of edges at `n` (ordered pairs `(n, n')` in `E`). -/
lemma card_filter_eq_sum_deg [Fintype N] (c : Config N P G) (k l : P) (g g' : G) :
    (c.E.filter fun e => c.cls k e.1 = g ∧ c.cls l e.1 = g').card
      = ∑ n ∈ Finset.univ.filter (fun n => c.cls k n = g ∧ c.cls l n = g'),
          (c.E.filter fun e => e.1 = n).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := Finset.univ.filter fun n => c.cls k n = g ∧ c.cls l n = g')
    (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨he, rfl⟩
    exact ⟨⟨he, (Finset.mem_filter.mp hn).2⟩, rfl⟩

/-- The number of ordered edges crossing the merge `k`. -/
noncomputable def crossCount (c : Config N P G) (k : P) : ℕ :=
  (c.E.filter fun e => c.cls k e.1 ≠ c.cls k e.2).card

/-- `E_k`: the number of edges crossing the merge `k`. -/
noncomputable def crossEdges (c : Config N P G) (k : P) : ℝ := (crossCount c k : ℝ) / 2

lemma sum_swap {c : Config N P G} (hs : c.Symm) (F : N × N → ℝ) :
    ∑ e ∈ c.E, F e.swap = ∑ e ∈ c.E, F e :=
  Finset.sum_nbij' Prod.swap Prod.swap hs hs (by simp) (by simp) (by simp)

lemma sum_fiber [Fintype G] (c : Config N P G) (f : N × N → G × G) (φ : G → G → ℝ) :
    ∑ e ∈ c.E, φ (f e).1 (f e).2
      = ∑ p : G × G, ((c.E.filter fun e => f e = p).card : ℝ) * φ p.1 p.2 := by
  rw [← Finset.sum_fiberwise c.E f]
  apply Finset.sum_congr rfl
  intro p _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro e he
  rw [(Finset.mem_filter.mp he).2]

lemma balanced_sum [Fintype G] {c : Config N P G} {k l : P} (hb : BalancedPair c k l)
    (φ : G → G → ℝ) :
    ∑ e ∈ c.E, φ (c.cls k e.1) (c.cls l e.2) = ∑ e ∈ c.E, φ (c.cls k e.1) (c.cls l e.1) := by
  have h1 := sum_fiber c (fun e => (c.cls k e.1, c.cls l e.2)) φ
  have h2 := sum_fiber c (fun e => (c.cls k e.1, c.cls l e.1)) φ
  simp only at h1 h2
  rw [h1, h2]
  apply Finset.sum_congr rfl
  rintro ⟨g, g'⟩ _
  have := hb g g'
  simp only [Prod.mk.injEq]
  rw [this]

lemma dist_hub_le_delta [Finite G] (pl : Placement N P G X) (k : P) (g g' : G) :
    dist (pl.hub k g) (pl.hub k g') ≤ delta dist pl k :=
  le_ciSup (f := fun p : G × G => dist (pl.hub k p.1) (pl.hub k p.2))
    (Set.finite_range _).bddAbove (g, g')

lemma sum_hub_sq_le [Finite G] (c : Config N P G) (pl : Placement N P G X) (k : P) :
    ∑ e ∈ c.E, dist (pl.hub k (c.cls k e.1)) (pl.hub k (c.cls k e.2)) ^ 2
      ≤ (crossCount c k : ℝ) * delta dist pl k ^ 2 := by
  have h : ∀ e ∈ c.E, dist (pl.hub k (c.cls k e.1)) (pl.hub k (c.cls k e.2)) ^ 2
      ≤ if c.cls k e.1 ≠ c.cls k e.2 then delta dist pl k ^ 2 else 0 := by
    intro e _
    split_ifs with h
    · exact pow_le_pow_left₀ dist_nonneg (dist_hub_le_delta pl k _ _) 2
    · rw [not_not] at h; rw [h, dist_self]; norm_num
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **Theorem 3.2 (two-merge cap).** Let `γ` be a (CN) interpolation of the space `X`. For a
configuration (symmetric edge set) whose merges `k`, `l` are balanced, and every placement in `X`
with `δ_k, δ_l > 0`:  `b_k + b_l ≤ √(E (E_k + E_l))`, `E_k` the number of edges crossing `k`. -/
theorem cap_two [Fintype G] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ) (c : Config N P G)
    (hs : c.Symm) (pl : Placement N P G X) {k l : P} (hb : BalancedPair c k l)
    (hδk : 0 < delta dist pl k) (hδl : 0 < delta dist pl l) :
    bval dist c pl k + bval dist c pl l
      ≤ √(numEdges c * (crossEdges c k + crossEdges c l)) := by
  set δk := delta dist pl k with hδk_def
  set δl := delta dist pl l with hδl_def
  have hsum : 0 < δk + δl := by linarith
  set t : ℝ := δk / (δk + δl) with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht_def, div_le_one hsum]; linarith
  have h1t : 1 - t = δl / (δk + δl) := by rw [ht_def]; field_simp; ring
  -- the interpolated hub of a node
  set β : N → X := fun n => γ t (pl.hub k (c.cls k n)) (pl.hub l (c.cls l n)) with hβ_def
  have hβ : ∀ n z, CN t (pl.hub k (c.cls k n)) (pl.hub l (c.cls l n)) (β n) z :=
    fun n z => hγ t ht0 ht1 _ _ z
  -- per-edge bounds
  have hedge : ∀ e ∈ c.E, (1 - t) * saving dist c pl k e + t * saving dist c pl l e
      ≤ dist (β e.1) (β e.2) := fun e _ => edge_bound ht0 ht1 (hβ e.1 _) (hβ e.2 _)
  have hsq : ∀ e ∈ c.E, dist (β e.1) (β e.2) ^ 2
      ≤ (1 - t) ^ 2 * dist (pl.hub k (c.cls k e.1)) (pl.hub k (c.cls k e.2)) ^ 2
        + t ^ 2 * dist (pl.hub l (c.cls l e.1)) (pl.hub l (c.cls l e.2)) ^ 2
        + t * (1 - t) * (dist (pl.hub k (c.cls k e.1)) (pl.hub l (c.cls l e.2)) ^ 2
          + dist (pl.hub l (c.cls l e.1)) (pl.hub k (c.cls k e.2)) ^ 2
          - dist (pl.hub k (c.cls k e.1)) (pl.hub l (c.cls l e.1)) ^ 2
          - dist (pl.hub k (c.cls k e.2)) (pl.hub l (c.cls l e.2)) ^ 2) :=
    fun e _ => beta_sq_bound ht0 ht1 (hβ e.2 _) (hβ e.1 _) (hβ e.1 _)
  -- abbreviations for the sums
  set A := ∑ e ∈ c.E, saving dist c pl k e with hA
  set B := ∑ e ∈ c.E, saving dist c pl l e with hB
  set D := ∑ e ∈ c.E, dist (β e.1) (β e.2) with hD
  set Q := ∑ e ∈ c.E, dist (β e.1) (β e.2) ^ 2 with hQ
  have hAB : (1 - t) * A + t * B ≤ D := by
    rw [hA, hB, hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hedge
  -- the cross terms cancel by balance
  set φ : G → G → ℝ := fun g g' => dist (pl.hub k g) (pl.hub l g') ^ 2 with hφ
  set S0 := ∑ e ∈ c.E, φ (c.cls k e.1) (c.cls l e.1) with hS0
  have c1 : ∑ e ∈ c.E, dist (pl.hub k (c.cls k e.1)) (pl.hub l (c.cls l e.2)) ^ 2 = S0 :=
    balanced_sum hb φ
  have c2 : ∑ e ∈ c.E, dist (pl.hub l (c.cls l e.1)) (pl.hub k (c.cls k e.2)) ^ 2 = S0 := by
    rw [← c1, ← sum_swap hs]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [dist_comm]
  have c3 : ∑ e ∈ c.E, dist (pl.hub k (c.cls k e.2)) (pl.hub l (c.cls l e.2)) ^ 2 = S0 := by
    rw [hS0, ← sum_swap hs]
    apply Finset.sum_congr rfl
    intro e _
    rfl
  have hQle : Q ≤ (1 - t) ^ 2 * (crossCount c k * δk ^ 2) + t ^ 2 * (crossCount c l * δl ^ 2) := by
    have h := Finset.sum_le_sum hsq
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    rw [c1, c2, c3] at h
    have hk := sum_hub_sq_le c pl k
    have hl := sum_hub_sq_le c pl l
    have hk' := mul_le_mul_of_nonneg_left hk (sq_nonneg (1 - t))
    have hl' := mul_le_mul_of_nonneg_left hl (sq_nonneg t)
    have : S0 = ∑ e ∈ c.E, dist (pl.hub k (c.cls k e.1)) (pl.hub l (c.cls l e.1)) ^ 2 := rfl
    rw [← this] at h
    linarith
  have hCS : D ^ 2 ≤ (c.E.card : ℝ) * Q := sq_sum_le_card_mul_sum_sq
  -- assemble
  have hb1 : bval dist c pl k = A / 2 / δk := by unfold bval; rw [L_sub_H dist c pl hs]
  have hb2 : bval dist c pl l = B / 2 / δl := by unfold bval; rw [L_sub_H dist c pl hs]
  rw [hb1, hb2]
  unfold numEdges crossEdges
  apply cap_arith hδk hδl _ hCS (Nat.cast_nonneg _)
  · rw [h1t, ht_def] at hQle
    have e : (δl / (δk + δl)) ^ 2 * (crossCount c k * δk ^ 2)
        + (δk / (δk + δl)) ^ 2 * (crossCount c l * δl ^ 2)
        = (δk * δl) ^ 2 * (crossCount c k + crossCount c l) / (δk + δl) ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at hQle
    exact hQle
  · have := mul_le_mul_of_nonneg_left hAB hsum.le
    rw [h1t, ht_def] at this
    have e : (δk + δl) * (δl / (δk + δl) * A + δk / (δk + δl) * B) = δl * A + δk * B := by
      field_simp
    rw [e] at this
    exact this

/-- A balanced configuration in which every edge crosses both merges has
`min(b_k, b_l)/E ≤ 1/√2` (Theorem 3.2, "in particular"). -/
theorem cap_balanced_crossing [Fintype G] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ)
    (c : Config N P G) (hs : c.Symm) (pl : Placement N P G X) {k l : P} (hb : BalancedPair c k l)
    (hk : ∀ e ∈ c.E, c.cls k e.1 ≠ c.cls k e.2) (hl : ∀ e ∈ c.E, c.cls l e.1 ≠ c.cls l e.2)
    (hδk : 0 < delta dist pl k) (hδl : 0 < delta dist pl l) :
    min (bval dist c pl k / numEdges c) (bval dist c pl l / numEdges c) ≤ 1 / √2 := by
  have h := cap_two hγ c hs pl hb hδk hδl
  have ek : crossEdges c k = numEdges c := by
    unfold crossEdges crossCount numEdges
    rw [Finset.filter_true_of_mem hk]
  have el : crossEdges c l = numEdges c := by
    unfold crossEdges crossCount numEdges
    rw [Finset.filter_true_of_mem hl]
  rw [ek, el] at h
  have hE : 0 ≤ numEdges c := by unfold numEdges; positivity
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √(numEdges c * (numEdges c + numEdges c)) = √2 * numEdges c := by
    rw [show numEdges c * (numEdges c + numEdges c) = 2 * numEdges c ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hE]
  rw [hsq] at h
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hmin : min (bval dist c pl k / numEdges c) (bval dist c pl l / numEdges c)
        ≤ (bval dist c pl k / numEdges c + bval dist c pl l / numEdges c) / 2 := by
      rcases le_total (bval dist c pl k / numEdges c) (bval dist c pl l / numEdges c) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    refine hmin.trans ?_
    rw [← add_div, div_div, div_le_div_iff₀ (by positivity) h2]
    have : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith

end Cap

/-! ## The net: balance, crossing edges, and Cor. 3.4 -/

section Net

variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {P : Type*} (S : Slopes K P)

omit [Fintype K] in
@[simp] lemma netConfig_cls [Fintype K] (k : P) (a : Node K m) :
    (netConfig S).cls k a = a *ᵥ S.x k := rfl

@[simp] lemma mem_netConfig_E (a a' : Node K m) : (a, a') ∈ (netConfig S).E ↔ a ≠ a' := by
  simp [netConfig]

/-- **The full level of a `p`-net is balanced for every pair of merges** (paper §2.3): two lines of
different classes meet in one node `n₀`, and both counts are `g² − 1`. -/
theorem net_balanced {k l : P} (hkl : k ≠ l) : BalancedPair (netConfig (m := m) S) k l := by
  intro y y'
  have hli := S.indep k l hkl
  obtain ⟨n₀, ⟨h1, h2⟩, huniq⟩ := existsUnique_meet (m := m) hli y y'
  have hL : ((netConfig (m := m) S).E.filter fun e =>
      (netConfig S).cls k e.1 = y ∧ (netConfig S).cls l e.2 = y')
      = (((Finset.univ.filter fun a : Node K m => a *ᵥ S.x k = y)
          ×ˢ (Finset.univ.filter fun a : Node K m => a *ᵥ S.x l = y')).erase (n₀, n₀)) := by
    ext ⟨a, a'⟩
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, mem_netConfig_E, netConfig_cls, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_product, Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨hne, hy, hy'⟩
      exact ⟨fun ⟨e1, e2⟩ => hne (e1.trans e2.symm), hy, hy'⟩
    · rintro ⟨hn, hy, hy'⟩
      refine ⟨fun e => hn ⟨huniq a ⟨hy, ?_⟩, huniq a' ⟨?_, hy'⟩⟩, hy, hy'⟩
      · rw [e]; exact hy'
      · rw [← e]; exact hy
  have hR : ((netConfig (m := m) S).E.filter fun e =>
      (netConfig S).cls k e.1 = y ∧ (netConfig S).cls l e.1 = y')
      = ((({n₀} : Finset (Node K m)) ×ˢ (Finset.univ : Finset (Node K m))).erase (n₀, n₀)) := by
    ext ⟨a, a'⟩
    rw [Finset.mem_filter]
    simp only [mem_netConfig_E, netConfig_cls, Finset.mem_univ,
      Finset.mem_erase, Finset.mem_product, Prod.mk.injEq, ne_eq, Finset.mem_singleton, and_true]
    constructor
    · rintro ⟨hne, hy, hy'⟩
      have ha := huniq a ⟨hy, hy'⟩
      exact ⟨fun ⟨e1, e2⟩ => hne (e1.trans e2.symm), ha⟩
    · rintro ⟨hn, rfl⟩
      exact ⟨fun e => hn ⟨rfl, e.symm⟩, h1, h2⟩
  have key : ((netConfig (m := m) S).E.filter fun e =>
      (netConfig S).cls k e.1 = y ∧ (netConfig S).cls l e.2 = y').card
      = ((netConfig (m := m) S).E.filter fun e =>
      (netConfig S).cls k e.1 = y ∧ (netConfig S).cls l e.1 = y').card := by
    rw [hL, hR, Finset.card_erase_of_mem (by simp [h1, h2]), Finset.card_erase_of_mem (by simp),
      Finset.card_product, Finset.card_product, card_line hli y, card_line (indep_symm hli) y',
      Finset.card_singleton, Finset.card_univ, card_node]
    congr 1; ring
  convert key using 2 <;> (ext x; simp only [Finset.mem_filter])

/-- The number of ordered edges of the net level crossing the merge `k`: `g² (g² − g)`
(so `E_× = E g/(g+1)`). -/
theorem net_crossCount {k l : P} (hkl : k ≠ l) :
    crossCount (netConfig (m := m) S) k
      = Fintype.card (Node K m) * (Fintype.card (Node K m) - Fintype.card K ^ m) := by
  have hli := S.indep k l hkl
  unfold crossCount
  have e := Finset.card_bijective
    (s := (netConfig (m := m) S).E.filter fun e =>
      (netConfig S).cls k e.1 ≠ (netConfig S).cls k e.2)
    (t := (Finset.univ : Finset (Node K m))
      ×ˢ (Finset.univ.filter fun b : Node K m => ¬ b *ᵥ S.x k = 0))
    (Equiv.prodShear (Equiv.refl (Node K m)) fun a => Equiv.subLeft a)
    (Equiv.bijective _) (by
      rintro ⟨a, a'⟩
      rw [Finset.mem_filter]
      simp only [Finset.mem_filter, mem_netConfig_E, netConfig_cls, Finset.mem_univ, true_and,
        Equiv.prodShear_apply, Equiv.refl_apply, Equiv.subLeft_apply, Finset.mem_product,
        sub_mulVec, sub_eq_zero, ne_eq]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun e => h (by rw [e]), h⟩)
  have key : ((netConfig (m := m) S).E.filter fun e =>
      (netConfig S).cls k e.1 ≠ (netConfig S).cls k e.2).card
      = Fintype.card (Node K m) * (Fintype.card (Node K m) - Fintype.card K ^ m) := by
    rw [e, Finset.card_product, Finset.card_univ]
    congr 1
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Node K m)))
      (fun b : Node K m => b *ᵥ S.x k = 0)
    rw [card_ker_slope hli, Finset.card_univ] at h1
    omega
  convert key using 2
  ext x; simp only [Finset.mem_filter]

variable {X : Type*} [PseudoMetricSpace X]

/-- **Cor. 3.4 (the cap on `p`-nets).** Let `γ` be a (CN) interpolation of `X` (every CAT(0) space
has one). For every placement of the full level of the net `𝒩(q, m, P)`, `p ≥ 2`, `m ≥ 1`, in `X`:
`value ≤ √(g/(2(g+1)))`, `g = q^m`. -/
theorem cap_net [Finite P] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ) {k l : P} (hkl : k ≠ l)
    (hm : 1 ≤ m) (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (netConfig S) pl
      ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq' : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hg : (1 : ℝ) < (Fintype.card K : ℝ) ^ m := one_lt_pow₀ hq' (by omega)
  set g : ℝ := (Fintype.card K : ℝ) ^ m with hg_def
  have hbdd : BddBelow (Set.range fun k => bval dist (netConfig S) pl k
      / numEdges (netConfig (m := m) S)) := (Set.finite_range _).bddBelow
  have hvk : value dist (netConfig S) pl ≤ bval dist (netConfig S) pl k
      / numEdges (netConfig (m := m) S) := ciInf_le hbdd k
  have hvl : value dist (netConfig S) pl ≤ bval dist (netConfig S) pl l
      / numEdges (netConfig (m := m) S) := ciInf_le hbdd l
  have hr0 : 0 ≤ √(g / (2 * (g + 1))) := Real.sqrt_nonneg _
  have hδ0 : ∀ j : P, 0 ≤ delta dist pl j :=
    fun j => dist_nonneg.trans (dist_hub_le_delta pl j 0 0)
  by_cases hδk : delta dist pl k = 0
  · have : bval dist (netConfig S) pl k = 0 := by unfold bval; rw [hδk, div_zero]
    rw [this, zero_div] at hvk; exact hvk.trans hr0
  by_cases hδl : delta dist pl l = 0
  · have : bval dist (netConfig S) pl l = 0 := by unfold bval; rw [hδl, div_zero]
    rw [this, zero_div] at hvl; exact hvl.trans hr0
  have hcap := cap_two hγ (netConfig (m := m) S) (netConfig_symm S) pl (net_balanced S hkl)
    (lt_of_le_of_ne (hδ0 k) (Ne.symm hδk)) (lt_of_le_of_ne (hδ0 l) (Ne.symm hδl))
  -- the counts
  have hcN : (Fintype.card (Node K m) : ℝ) = g ^ 2 := by rw [card_node]; push_cast; rfl
  have hle : Fintype.card K ^ m ≤ Fintype.card (Node K m) := by
    rw [card_node, sq]; exact Nat.le_mul_self _
  have hXk : crossEdges (netConfig (m := m) S) k = g ^ 2 * (g ^ 2 - g) / 2 := by
    unfold crossEdges
    rw [net_crossCount S hkl, Nat.cast_mul, Nat.cast_sub hle, hcN]; push_cast; rfl
  have hXl : crossEdges (netConfig (m := m) S) l = g ^ 2 * (g ^ 2 - g) / 2 := by
    unfold crossEdges
    rw [net_crossCount S hkl.symm, Nat.cast_mul, Nat.cast_sub hle, hcN]; push_cast; rfl
  have hE : numEdges (netConfig (m := m) S) = g ^ 2 * (g ^ 2 - 1) / 2 := by
    rw [numEdges_netConfig, hcN]
  have hEpos : 0 < numEdges (netConfig (m := m) S) := by
    rw [hE]
    have h1 : 0 < g ^ 2 - 1 := by nlinarith
    have h2 : 0 < g ^ 2 := by positivity
    exact div_pos (mul_pos h2 h1) two_pos
  rw [hXk, hXl] at hcap
  have hrw : numEdges (netConfig (m := m) S) * (g ^ 2 * (g ^ 2 - g) / 2 + g ^ 2 * (g ^ 2 - g) / 2)
      = (2 * numEdges (netConfig (m := m) S)) ^ 2 * (g / (2 * (g + 1))) := by
    rw [hE]
    have : g + 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hcap
  have hsum : 2 * value dist (netConfig S) pl * numEdges (netConfig (m := m) S)
      ≤ bval dist (netConfig S) pl k + bval dist (netConfig S) pl l := by
    rw [le_div_iff₀ hEpos] at hvk hvl
    linarith
  have : 2 * value dist (netConfig S) pl * numEdges (netConfig (m := m) S)
      ≤ 2 * numEdges (netConfig (m := m) S) * √(g / (2 * (g + 1))) := hsum.trans hcap
  nlinarith

end Net

end PortsLean.FiltA
