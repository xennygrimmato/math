import PortsLean.FiltCap

/-!
# Theorem A of the barrier paper (the geometric barrier), assembled

Source: `research/sat3/paper-barriers/main.tex` `thm:A`; `research/sat3/q1-notes.md` Theorem A;
referee report `research/sat3/review-q1.md` §§1–2.

Paper statement (for a prime power `q`, `m ≥ 2`, `g = q^m`, `P ⊆ P¹(F_q)` with `p ≥ 2`):

  `1/√2 − ((q+1)/√2 − 1)/(g+1) ≤ F_CAT(𝒩(q,m,P)) ≤ √(g/(2(g+1)))`,

and `F_CAT(C) = 1/√2` on every balanced set `C` of generic edges, where `F_CAT` is the supremum of
the value over placements in CAT(0) spaces.

What is proved here, and from what:

* `theoremA_upper` (no hypothesis on the space beyond (CN)): in every pseudometric space with a (CN)
  interpolation map, every placement of the full level of the net has value `≤ √(g/(2(g+1)))`.
* `theoremA_lower` (no hypothesis at all for `d = filtDist`, `pt = id`): for every distance
  function realising the apartments of the filtration space of `F_q² ⊕ F_q^m` and every `ε > 0`
  there is a placement of value `> (g−q)/(√2(g+1)) + 1/(g+1) − ε`.
* `theoremA` : the two together **under the single hypothesis `FiltModel`** (Fact 1.2 of the notes:
  the filtration space is a (CN) metric space in which every apartment is Euclidean).
  `theoremA_iSup` is the same as bounds for the supremum of the value over placements in the model.
* (in `FiltPlacement.lean`) `tendsto_value_placementA`, `value_placementA_lt`: the value of the
  placement tends to exactly `(g−q)/(√2(g+1)) + 1/(g+1)` and is strictly smaller at every finite `T`.
* `value_generic`, `tendsto_value_generic`, `cap_generic`: on every set of generic edges the
  placement has value `sGen T/√2 → 1/√2` (strictly below `1/√2` for every finite `T`); on a balanced
  one no placement in a (CN) space has value above `1/√2`. `genAll_balanced`: the set of all generic
  edges of the net is balanced (for `m = 2` this is `X_q(P)`).
* `stdSlopes`, `theoremA_F2`: the hypotheses on the slopes are satisfiable (`p = 3` over any field;
  `q = 2`, `p = 3` is the 3-net of `F_2^m`).
-/

namespace PortsLean.FiltA

open Module Submodule Matrix Filter Topology PortsLean.Bimedian

open Classical

/-- A fixed-point-free permutation (a "cyclic order") exists on every finite type with at least two
elements. -/
theorem exists_perm_ne {P : Type*} [Fintype P] (hp : 2 ≤ Fintype.card P) :
    ∃ σ : Equiv.Perm P, ∀ k, σ k ≠ k := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card P = n + 2 := ⟨Fintype.card P - 2, by omega⟩
  let e : P ≃ Fin (n + 2) := (Fintype.equivFin P).trans (finCongr hn)
  refine ⟨e.trans ((finRotate (n + 2)).trans e.symm), fun k hk => ?_⟩
  have h1 : finRotate (n + 2) (e k) = e k := by
    have := congrArg e hk
    simp at this
  have h2 := coe_finRotate (e k)
  rw [h1] at h2
  split_ifs at h2 with h
  · rw [h] at h2; simp at h2
  · omega

/-- The cap is below `1/√2` for every finite `g`. -/
lemma cap_lt {g : ℝ} (hg : 0 ≤ g) : √(g / (2 * (g + 1))) < 1 / √2 := by
  rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num), Real.sqrt_one]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-! ## Sets of generic edges -/

section GenericSets

variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {P : Type*} (S : Slopes K P)
  (σ : Equiv.Perm P) (k₀ : P) {Y : Type*} {d : Y → Y → ℝ}
  {pt : (ℝ → Submodule K (Vsp K m)) → Y}

/-- A set `C` of edges of the net (as ordered pairs), with the induced merges. -/
noncomputable def genConfig (C : Finset (Node K m × Node K m)) :
    Config (Node K m) P (Fin m → K) := ⟨C, fun k a => a *ᵥ S.x k⟩

omit [Fintype K] in
/-- A generic edge crosses every class. -/
lemma generic_cross {a a' : Node K m} (hg : Generic (a - a')) (k : P) :
    a *ᵥ S.x k ≠ a' *ᵥ S.x k := by
  intro h
  have : (a - a') *ᵥ S.x k = 0 := by rw [sub_mulVec, h, sub_self]
  exact S.ne_zero k (generic_iff_ker.mp hg _ this)

variable {S σ k₀}

/-- **On every set of generic edges the placement has value exactly `sGen T/√2`**
`= (2T + 1 − 2√(T² + ½))/√2`, in every merge. -/
theorem value_generic [Finite P] (hd : Realizes d pt) (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    {C : Finset (Node K m × Node K m)} (hC : ∀ e ∈ C, Generic (e.1 - e.2))
    (hs : (genConfig S C).Symm) (hne : C.Nonempty) :
    value d (genConfig S C) ((placementA S σ k₀ T).map pt) = sGen T / √2 := by
  have hsum : ∀ k : P, ∑ e ∈ (genConfig S C).E,
      saving d (genConfig S C) ((placementA S σ k₀ T).map pt) k e = C.card * sGen T := by
    intro k
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    rintro ⟨a, a'⟩ he
    exact saving_gen hd hT (hC _ he) k
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hne
  have h2 : (0 : ℝ) < √2 := by positivity
  have hb : ∀ k : P, bval d (genConfig S C) ((placementA S σ k₀ T).map pt) k
      / numEdges (genConfig S C) = sGen T / √2 := by
    intro k
    unfold bval
    rw [L_sub_H d _ _ hs, hsum]
    have hδ : delta d ((placementA S σ k₀ T).map pt) k = √2 := delta_placementA hd hm T k
    rw [hδ]
    unfold numEdges
    have : ((genConfig (P := P) S C).E.card : ℝ) = C.card := rfl
    rw [this]
    field_simp
  have : Nonempty P := ⟨k₀⟩
  unfold value
  simp_rw [hb]
  exact ciInf_const

/-- On every set of generic edges the value of the placement tends to `1/√2` as `T → ∞`. -/
theorem tendsto_value_generic [Finite P] (hd : Realizes d pt) (hm : 1 ≤ m)
    {C : Finset (Node K m × Node K m)} (hC : ∀ e ∈ C, Generic (e.1 - e.2))
    (hs : (genConfig S C).Symm) (hne : C.Nonempty) :
    Tendsto (fun T => value d (genConfig S C) ((placementA S σ k₀ T).map pt)) atTop
      (𝓝 (1 / √2)) := by
  refine (tendsto_sGen.div_const √2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (value_generic hd hm hT hC hs hne).symm

/-- …and stays strictly below `1/√2` for every finite `T` (a supremum, not attained by these
legs). -/
theorem value_generic_lt [Finite P] (hd : Realizes d pt) (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    {C : Finset (Node K m × Node K m)} (hC : ∀ e ∈ C, Generic (e.1 - e.2))
    (hs : (genConfig S C).Symm) (hne : C.Nonempty) :
    value d (genConfig S C) ((placementA S σ k₀ T).map pt) < 1 / √2 := by
  rw [value_generic hd hm hT hC hs hne]
  exact div_lt_div_of_pos_right (sGen_lt_one T) (by positivity)

/-- **The cap on balanced sets of generic edges**: if two of the merges are balanced on `C`, no
placement of `C` in a (CN) space has value above `1/√2`. -/
theorem cap_generic [Finite P] {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X → X → X}
    (hγ : IsCNInterp γ) {C : Finset (Node K m × Node K m)} (hC : ∀ e ∈ C, Generic (e.1 - e.2))
    (hs : (genConfig S C).Symm) {k l : P} (hb : BalancedPair (genConfig S C) k l)
    (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (genConfig S C) pl ≤ 1 / √2 := by
  have hbdd : BddBelow (Set.range fun k => bval dist (genConfig S C) pl k
      / numEdges (genConfig S C)) := (Set.finite_range _).bddBelow
  have hvk : value dist (genConfig S C) pl ≤ bval dist (genConfig S C) pl k
      / numEdges (genConfig S C) := ciInf_le hbdd k
  have hvl : value dist (genConfig S C) pl ≤ bval dist (genConfig S C) pl l
      / numEdges (genConfig S C) := ciInf_le hbdd l
  have hr0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hδ0 : ∀ j : P, 0 ≤ delta dist pl j :=
    fun j => dist_nonneg.trans (dist_hub_le_delta pl j 0 0)
  by_cases hδk : delta dist pl k = 0
  · have : bval dist (genConfig S C) pl k = 0 := by unfold bval; rw [hδk, div_zero]
    rw [this, zero_div] at hvk; exact hvk.trans hr0
  by_cases hδl : delta dist pl l = 0
  · have : bval dist (genConfig S C) pl l = 0 := by unfold bval; rw [hδl, div_zero]
    rw [this, zero_div] at hvl; exact hvl.trans hr0
  exact (le_min hvk hvl).trans (cap_balanced_crossing hγ _ hs pl hb
    (fun e he => generic_cross S (hC e he) k) (fun e he => generic_cross S (hC e he) l)
    (lt_of_le_of_ne (hδ0 k) (Ne.symm hδk)) (lt_of_le_of_ne (hδ0 l) (Ne.symm hδl)))

/-- All generic edges of the net, as ordered pairs. For `m = 2` this is the configuration
`X_q(P)` of the paper (`X_4` for `q = 2`, `P = {0, ∞, 1}`). -/
noncomputable def genAll (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Finset (Node K m × Node K m) := Finset.univ.filter fun e => Generic (e.1 - e.2)

lemma genAll_generic : ∀ e ∈ genAll K m, Generic (e.1 - e.2) :=
  fun _ he => (Finset.mem_filter.mp he).2

variable (S) in
lemma genAll_symm : (genConfig (P := P) S (genAll K m)).Symm := by
  intro e he
  have hg : Generic (e.1 - e.2) := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  show Generic (e.2 - e.1)
  rw [← neg_sub, generic_neg]; exact hg

variable (S) in
/-- **The set of all generic edges of the net is balanced** for every pair of merges: both counts
are the number `(g−1)(g−q)` of rank-2 matrices. (For `m = 2`: `X_q(P)` is balanced, the first half
of `lem:XD` of the paper.) -/
theorem genAll_balanced {k l : P} (hkl : k ≠ l) :
    BalancedPair (genConfig S (genAll K m)) k l := by
  intro y y'
  have hli := S.indep k l hkl
  have hbij := evalBij (m := m) hli
  have key : ((genConfig S (genAll K m)).E.filter fun e =>
      (genConfig S (genAll K m)).cls k e.1 = y ∧ (genConfig S (genAll K m)).cls l e.2 = y').card
      = ((genConfig S (genAll K m)).E.filter fun e =>
      (genConfig S (genAll K m)).cls k e.1 = y ∧ (genConfig S (genAll K m)).cls l e.1 = y').card := by
    refine (Finset.card_bij (t := Finset.univ.filter fun b : Node K m => Generic b)
      (fun e _ => e.1 - e.2) ?_ ?_ ?_).trans
      (Finset.card_bij (t := Finset.univ.filter fun b : Node K m => Generic b)
      (fun e _ => e.1 - e.2) ?_ ?_ ?_).symm
    · intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.1).2⟩
    · rintro ⟨a, a'⟩ h1 ⟨c, c'⟩ h2 heq
      rw [Finset.mem_filter] at h1 h2
      have hak : a *ᵥ S.x k = y := h1.2.1
      have ha'l : a' *ᵥ S.x l = y' := h1.2.2
      have hck : c *ᵥ S.x k = y := h2.2.1
      have hc'l : c' *ᵥ S.x l = y' := h2.2.2
      have heq' : a - a' = c - c' := heq
      have hac : a - c = a' - c' := sub_eq_sub_iff_sub_eq_sub.mp heq'
      have h0 : a - c = 0 := eq_zero_of_indep hli _ (by rw [sub_mulVec, hak, hck, sub_self])
        (by rw [hac, sub_mulVec, ha'l, hc'l, sub_self])
      have hac0 : a = c := sub_eq_zero.mp h0
      rw [hac0] at heq'
      rw [hac0, sub_right_injective heq']
    · intro b hb
      obtain ⟨a, ha⟩ := hbij.2 (y, y' + b *ᵥ S.x l)
      have ha1 : a *ᵥ S.x k = y := congrArg Prod.fst ha
      have ha2 : a *ᵥ S.x l = y' + b *ᵥ S.x l := congrArg Prod.snd ha
      refine ⟨(a, a - b), ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha1, ?_⟩
      · show Generic (a - (a - b))
        rw [sub_sub_cancel]; exact (Finset.mem_filter.mp hb).2
      · show (a - b) *ᵥ S.x l = y'
        rw [sub_mulVec, ha2, add_sub_cancel_right]
    · intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.1).2⟩
    · rintro ⟨a, a'⟩ h1 ⟨c, c'⟩ h2 heq
      rw [Finset.mem_filter] at h1 h2
      have hak : a *ᵥ S.x k = y := h1.2.1
      have hal : a *ᵥ S.x l = y' := h1.2.2
      have hck : c *ᵥ S.x k = y := h2.2.1
      have hcl : c *ᵥ S.x l = y' := h2.2.2
      have hac0 : a = c := hbij.1 (by simp only; rw [hak, hal, hck, hcl])
      have heq' : a - a' = c - c' := heq
      rw [hac0] at heq'
      rw [hac0, sub_right_injective heq']
    · intro b hb
      obtain ⟨n₀, hn⟩ := hbij.2 (y, y')
      refine ⟨(n₀, n₀ - b), ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Prod.fst hn,
        congrArg Prod.snd hn⟩
      show Generic (n₀ - (n₀ - b))
      rw [sub_sub_cancel]; exact (Finset.mem_filter.mp hb).2
  convert key using 2 <;> (ext x; simp only [Finset.mem_filter])

variable (S) in
/-- On the set of all generic edges of the net (`X_q(P)` for `m = 2`), no placement in a (CN)
space has value above `1/√2`, for `p ≥ 2` merges. -/
theorem cap_genAll [Finite P] {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X → X → X}
    (hγ : IsCNInterp γ) {k l : P} (hkl : k ≠ l) (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (genConfig S (genAll K m)) pl ≤ 1 / √2 :=
  cap_generic hγ genAll_generic (genAll_symm S) (genAll_balanced S hkl) pl

end GenericSets

/-! ## The full level: Theorem A -/

section Main

variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {P : Type*} [Fintype P]

/-- **Theorem A, lower bound.** For every finite field `K` (`q = |K|`), `m ≥ 2`, `g = q^m`, every
family `S` of `p ≥ 2` slopes, every distance function `d` on a set `Y` with a map `pt` from
filtrations of `K² ⊕ K^m` realising the apartments, and every `ε > 0`, there is a placement of the
full level of the net with value `> (g − q)/(√2 (g+1)) + 1/(g+1) − ε`. -/
theorem theoremA_lower (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P) {Y : Type*}
    {d : Y → Y → ℝ} {pt : (ℝ → Submodule K (Vsp K m)) → Y} (hd : Realizes d pt) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ pl : Placement (Node K m) P (Fin m → K) Y,
      valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε < value d (netConfig S) pl := by
  obtain ⟨σ, hσ⟩ := exists_perm_ne hp
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, hT⟩ := (theoremA_placement (S := S) (σ := σ) (k₀ := Classical.arbitrary P)
    hd hσ hm hε).exists
  exact ⟨_, hT⟩

/-- Theorem A, lower bound, for the intrinsic distance `filtDist` of the filtration space
(unconditional). -/
theorem theoremA_lower_filtDist (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ pl : Placement (Node K m) P (Fin m → K) (ℝ → Submodule K (Vsp K m)),
      valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε < value filtDist (netConfig S) pl :=
  theoremA_lower hm hp S realizes_filtDist hε

/-- **Theorem A, upper bound (Cor. 3.4).** In every pseudometric space with a (CN) interpolation
map, every placement of the full level of the net has value `≤ √(g/(2(g+1)))`. -/
theorem theoremA_upper (hm : 1 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P) {X : Type*}
    [PseudoMetricSpace X] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ)
    (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (netConfig S) pl
      ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))) := by
  obtain ⟨k, l, hkl⟩ := Fintype.exists_pair_of_one_lt_card (α := P) (by omega)
  exact cap_net S hγ hkl hm pl

/-- **The hypothesis that is not formalised** (Fact 1.2 of the notes / `fact:cat` of the paper):
a (CN) pseudometric space `Y` with a map `pt` from the filtrations of `V` such that every apartment
is Euclidean: whenever one basis is adapted to `F` and `G`, with level vectors at Euclidean distance
`r`, `dist (pt F) (pt G) = r`. The paper's `𝒞_N(q) = Cone(Δ) × ℝ` with `pt = id` is claimed to be
such a model (Bridson–Haefliger II.10A.4, II.3.14). -/
structure FiltModel.{w} (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- the underlying set -/
  Y : Type w
  [metric : PseudoMetricSpace Y]
  /-- the point of a filtration -/
  pt : (ℝ → Submodule K V) → Y
  apartment : ∀ F G r, IsDistOf F G r → dist (pt F) (pt G) = r
  /-- the interpolation (geodesic) map -/
  γ : ℝ → Y → Y → Y
  cn : IsCNInterp γ

attribute [instance] FiltModel.metric

/-- **Theorem A.** Let `K` be a finite field with `q` elements, `m ≥ 2`, `g = q^m`, `S` a family
of `p ≥ 2` slopes in `P¹(K)`, and `M` a model of the filtration space of `K² ⊕ K^m` (the
hypothesis `FiltModel`). Then for placements of the full level of the net `𝒩(q, m, P)` in `M`:

1. for every `ε > 0` some placement has value `> (g − q)/(√2 (g+1)) + 1/(g+1) − ε`;
2. every placement has value `≤ √(g/(2(g+1)))`;
3. `(g − q)/(√2 (g+1)) + 1/(g+1) = 1/√2 − ((q+1)/√2 − 1)/(g+1)`;
4. `(g − q)/(√2 (g+1)) + 1/(g+1) < √(g/(2(g+1))) < 1/√2`.

Statement 2 holds in every (CN) space (`theoremA_upper`); statement 1 needs only the apartments
(`theoremA_lower`). -/
theorem theoremA (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P)
    (M : FiltModel K (Vsp K m)) :
    (∀ ε : ℝ, 0 < ε → ∃ pl : Placement (Node K m) P (Fin m → K) M.Y,
        valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε < value dist (netConfig S) pl)
    ∧ (∀ pl : Placement (Node K m) P (Fin m → K) M.Y,
        value dist (netConfig S) pl
          ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))))
    ∧ valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
        = 1 / √2 - (((Fintype.card K : ℝ) + 1) / √2 - 1) / ((Fintype.card K : ℝ) ^ m + 1)
    ∧ valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
        < √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1)))
    ∧ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))) < 1 / √2 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hg : (0 : ℝ) < (Fintype.card K : ℝ) ^ m := by positivity
  refine ⟨fun ε hε => theoremA_lower hm hp S M.apartment hε,
    fun pl => theoremA_upper (by omega) hp S M.cn pl, valA_eq (by linarith),
    valA_lt_cap hq2 hg, cap_lt hg.le⟩

/-- Theorem A as bounds on the supremum of the value over all placements in the model `M`
("`F_CAT` within `M`"). -/
theorem theoremA_iSup (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P)
    (M : FiltModel K (Vsp K m)) :
    valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
        ≤ ⨆ pl : Placement (Node K m) P (Fin m → K) M.Y, value dist (netConfig S) pl
    ∧ ⨆ pl : Placement (Node K m) P (Fin m → K) M.Y, value dist (netConfig S) pl
        ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))) := by
  obtain ⟨h1, h2, -⟩ := theoremA hm hp S M
  have hbdd : BddAbove (Set.range fun pl : Placement (Node K m) P (Fin m → K) M.Y =>
      value dist (netConfig S) pl) := ⟨_, by rintro _ ⟨pl, rfl⟩; exact h2 pl⟩
  have hne : Nonempty (Placement (Node K m) P (Fin m → K) M.Y) :=
    ⟨⟨fun _ => M.pt (fun _ => ⊥), fun _ _ => M.pt (fun _ => ⊥)⟩⟩
  refine ⟨?_, ciSup_le h2⟩
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨pl, hpl⟩ := h1 ε hε
  have := le_ciSup hbdd pl
  linarith

end Main

/-! ## The hypotheses are satisfiable: three slopes over any field -/

/-- The slopes `0, ∞, 1` (representatives `(1,0), (0,1), (1,1)`), over any field. For `K = F_2`
these are all the points of `P¹`, and the net is the 3-net of the group `F_2^m`
(classes: rows, columns, their sum). -/
def stdSlopes (K : Type*) [Field K] : Slopes K (Fin 3) where
  x := ![![1, 0], ![0, 1], ![1, 1]]
  ne_zero := by
    intro k
    fin_cases k
    · intro h; have := congrFun h 0; simp at this
    · intro h; have := congrFun h 1; simp at this
    · intro h; have := congrFun h 0; simp at this
  indep := by
    intro k l hkl
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases k <;> fin_cases l <;> simp at hkl h0 h1 <;> simp_all

/-- Theorem A for the 3-net of the group `F_2^m`, `m ≥ 2` (`q = 2`, `p = 3`, `g = 2^m`). -/
theorem theoremA_F2 {m : ℕ} (hm : 2 ≤ m) (M : FiltModel (ZMod 2) (Vsp (ZMod 2) m)) :
    (∀ ε : ℝ, 0 < ε → ∃ pl : Placement (Node (ZMod 2) m) (Fin 3) (Fin m → ZMod 2) M.Y,
        valA 2 ((2 : ℝ) ^ m) - ε < value dist (netConfig (stdSlopes (ZMod 2))) pl)
    ∧ (∀ pl : Placement (Node (ZMod 2) m) (Fin 3) (Fin m → ZMod 2) M.Y,
        value dist (netConfig (stdSlopes (ZMod 2))) pl ≤ √((2 : ℝ) ^ m / (2 * ((2 : ℝ) ^ m + 1)))) := by
  obtain ⟨h1, h2, -⟩ := theoremA hm (by simp) (stdSlopes (ZMod 2)) M
  have hc : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hc] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end PortsLean.FiltA
