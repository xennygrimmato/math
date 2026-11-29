import PortsLean.FiltArith
import PortsLean.FiltDist
import PortsLean.FiltNet

/-!
# Theorem A of the barrier paper, layer L4 (placement side): the placement and its value

Source: `research/sat3/q1-notes.md` §2.2 and Theorem A; `research/sat3/paper-barriers/main.tex`
§2.3 (placements, savings, value) and §4.2 (`thm:A`).

## The value of a placement (paper §2.3)

`Config N P G`: nodes `N`, merges `P`, groups `G`; the edge set is a finset `E` of **ordered** pairs
(each edge `{n, n'}` occurs as `(n, n')` and `(n', n)`); `cls k n` is the group of `n` in merge `k`.
`Placement N P G X`: a point `leg (n, n')` for the leg at `n` of the edge `{n, n'}`, and a hub
`hub k G`. For a distance function `d : X → X → ℝ`:

  `Lsum = Σ_edges |e⁺e⁻|`, `Hsum k = Σ_legs |ℓ, o^k(ℓ)|`, `delta k = max |o^k_G o^k_G'|`,
  `bval k = (Lsum − Hsum k)/delta k`, `value = min_k bval k / |E|`.

## The placement of Theorem A

`placementA S σ k₀ T`, in the set of filtrations of `V = K² ⊕ K^m`: hubs `⟨(x_k, y)⟩` as
subspaces; legs of generic edges `legGen`, legs of rank-one edges `legOne` with the class
`assign (a − a')` (the successor `σ k` of the kernel class `k` if the kernel slope is in `P`,
else a fixed class `k₀`).

## Results

For every distance function `d` on a set `Y` and every map `pt` from filtrations to `Y` that
*realises the apartments* (`Realizes d pt`: whenever one basis is adapted to `F` and `G`, with level
vectors at Euclidean distance `r`, `d (pt F) (pt G) = r`) — in particular for `d = filtDist`,
`pt = id`:

* `saving_gen`, `saving_one`, `saving_zero`: the savings of the edges are `sGen T`, `sOne T`,
  `sZero T`; `delta_placementA`: `δ_k = √2`;
* `prop_2_1`: Prop. 2.1 of the notes for `filtDist`;
* `ratio_placementA`: the exact value of `b_k/|E|` at every `T > 0`;
* `theoremA_placement`: for every `ε > 0`, eventually in `T`,
  `value > (g−q)/(√2(g+1)) + 1/(g+1) − ε`;
* `value_placementA_lt`, `tendsto_value_placementA`: the value is strictly below
  `(g−q)/(√2(g+1)) + 1/(g+1)` at every finite `T` and tends to exactly this number.

Conventions that differ from the paper's wording are listed in `research/sat3/lean-theoremA.md`.
-/

namespace PortsLean.FiltA

open Module Submodule Matrix Filter Topology

open Classical

/-! ## Configurations, placements, value -/

/-- A configuration with its merges. `E` is the set of edges as ordered pairs. -/
structure Config (N P G : Type*) where
  /-- the edges, as ordered pairs (both orders of each edge) -/
  E : Finset (N × N)
  /-- `cls k n`: the group of the node `n` in the merge `k` -/
  cls : P → N → G

/-- The edge set is symmetric (it is a set of unordered pairs). -/
def Config.Symm {N P G : Type*} (c : Config N P G) : Prop := ∀ e ∈ c.E, e.swap ∈ c.E

/-- A placement: a point for every leg and a hub for every group of every merge. `leg (n, n')` is
the leg at `n` of the edge `{n, n'}`. -/
structure Placement (N P G X : Type*) where
  leg : N × N → X
  hub : P → G → X

/-- Push a placement forward along a map of spaces. -/
def Placement.map {N P G X Y : Type*} (pl : Placement N P G X) (pt : X → Y) :
    Placement N P G Y := ⟨fun e => pt (pl.leg e), fun k y => pt (pl.hub k y)⟩

section Value

variable {N P G X : Type*} (d : X → X → ℝ) (c : Config N P G) (pl : Placement N P G X)

/-- The saving of the edge `e` under the merge `k`:
`s^k_e = |e⁺e⁻| − |e⁺, o^k(n)| − |e⁻, o^k(n')|`. -/
def saving (k : P) (e : N × N) : ℝ :=
  d (pl.leg e) (pl.leg e.swap) - d (pl.leg e) (pl.hub k (c.cls k e.1))
    - d (pl.leg e.swap) (pl.hub k (c.cls k e.2))

/-- `L = Σ_e |e⁺e⁻|` (the sum over ordered pairs counts each edge twice). -/
noncomputable def Lsum : ℝ := (∑ e ∈ c.E, d (pl.leg e) (pl.leg e.swap)) / 2

/-- `H_k = Σ_legs |ℓ, o^k(ℓ)|` (one leg for each ordered pair). -/
noncomputable def Hsum (k : P) : ℝ := ∑ e ∈ c.E, d (pl.leg e) (pl.hub k (c.cls k e.1))

/-- `δ_k`: the largest hub–hub distance in merge `k`. -/
noncomputable def delta (k : P) : ℝ := ⨆ p : G × G, d (pl.hub k p.1) (pl.hub k p.2)

/-- `b_k = (L − H_k)/δ_k`. -/
noncomputable def bval (k : P) : ℝ := (Lsum d c pl - Hsum d c pl k) / delta d pl k

/-- The number of edges (unordered pairs). -/
noncomputable def numEdges : ℝ := (c.E.card : ℝ) / 2

/-- The value of a placement: `min_k b_k / |E|`. -/
noncomputable def value : ℝ := ⨅ k, bval d c pl k / numEdges c

/-- `L − H_k = Σ_e s^k_e` (the paper's `b_k δ_k = Σ_e s^k_e`); the sum over ordered pairs is twice
the sum over edges. -/
lemma L_sub_H (hs : c.Symm) (k : P) :
    Lsum d c pl - Hsum d c pl k = (∑ e ∈ c.E, saving d c pl k e) / 2 := by
  have hswap : ∑ e ∈ c.E, d (pl.leg e.swap) (pl.hub k (c.cls k e.2))
      = ∑ e ∈ c.E, d (pl.leg e) (pl.hub k (c.cls k e.1)) :=
    Finset.sum_nbij' Prod.swap Prod.swap hs hs (by simp) (by simp) (by simp)
  unfold Lsum Hsum saving
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswap]
  ring

end Value

/-! ## Realising the apartments -/

/-- `d` and `pt` realise the apartments of the filtration space: whenever a basis is adapted to both
`F` and `G`, `d (pt F) (pt G)` is the Euclidean distance of the level vectors. -/
def Realizes {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] (d : Y → Y → ℝ)
    (pt : (ℝ → Submodule K V) → Y) : Prop :=
  ∀ F G r, IsDistOf F G r → d (pt F) (pt G) = r

/-- The intrinsic distance `filtDist` realises the apartments. -/
theorem realizes_filtDist {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Realizes (K := K) (V := V) filtDist id := fun _ _ _ h => h.filtDist_eq

/-! ## The net and the placement -/

variable {K : Type*} [Field K] {m : ℕ} {P : Type*}

/-- The hub point `⟨(x, y)⟩` of `V = K² ⊕ K^m`. -/
def hubPt (x : Fin 2 → K) (y : Fin m → K) : Submodule K (Vsp K m) := K ∙ ((x, y) : Vsp K m)

lemma finrank_hubPt {x : Fin 2 → K} (hx : x ≠ 0) (y : Fin m → K) :
    finrank K (hubPt x y) = 1 := finrank_span_singleton (hub_ne_zero hx y)

section Assign

variable (S : Slopes K P) (σ : Equiv.Perm P) (k₀ : P)

/-- The class that receives the saving of a rank-one edge with difference `b`: the successor `σ k`
of the kernel class `k` if `b x_k = 0` for some `k ∈ P`, and `k₀` otherwise. -/
noncomputable def assign (b : Node K m) : P :=
  if h : ∃ k, b *ᵥ S.x k = 0 then σ h.choose else k₀

lemma assign_of_ker {b : Node K m} (hb : b ≠ 0) {k : P} (hk : b *ᵥ S.x k = 0) :
    assign S σ k₀ b = σ k := by
  unfold assign
  split_ifs with h
  · congr 1
    by_contra hne
    exact hb (eq_zero_of_indep (S.indep _ _ hne) b h.choose_spec hk)
  · exact absurd ⟨k, hk⟩ h

lemma assign_of_noker {b : Node K m} (h : ¬ ∃ k, b *ᵥ S.x k = 0) : assign S σ k₀ b = k₀ := by
  unfold assign; split_ifs; rfl

lemma assign_neg (b : Node K m) : assign S σ k₀ (-b) = assign S σ k₀ b := by
  by_cases hb : b = 0
  · subst hb; simp
  by_cases h : ∃ k, b *ᵥ S.x k = 0
  · obtain ⟨k, hk⟩ := h
    rw [assign_of_ker S σ k₀ (neg_ne_zero.mpr hb) (k := k) (by rw [neg_mulVec, hk, neg_zero]),
      assign_of_ker S σ k₀ hb hk]
  · rw [assign_of_noker S σ k₀ h, assign_of_noker]
    rintro ⟨k, hk⟩
    exact h ⟨k, by rw [neg_mulVec, neg_eq_zero] at hk; exact hk⟩

/-- The assigned class is crossed by the edge: `b x_{k₁} ≠ 0`. -/
lemma assign_ne (hσ : ∀ k, σ k ≠ k) {b : Node K m} (hb : b ≠ 0) :
    b *ᵥ S.x (assign S σ k₀ b) ≠ 0 := by
  by_cases h : ∃ k, b *ᵥ S.x k = 0
  · obtain ⟨k, hk⟩ := h
    rw [assign_of_ker S σ k₀ hb hk]
    intro h0
    exact hb (eq_zero_of_indep (S.indep k (σ k) (hσ k).symm) b hk h0)
  · intro h0; exact h ⟨_, h0⟩

/-- The leg at `e.1` of the edge `{e.1, e.2}`, at parameter `T`. -/
noncomputable def legA (T : ℝ) (e : Node K m × Node K m) : ℝ → Submodule K (Vsp K m) :=
  if Generic (e.1 - e.2) then legGen (nodePlane e.1) (nodePlane e.2) T
  else legOne (hubPt (S.x (assign S σ k₀ (e.1 - e.2))) (e.1 *ᵥ S.x (assign S σ k₀ (e.1 - e.2))))
    (hubPt (S.x (assign S σ k₀ (e.1 - e.2))) (e.2 *ᵥ S.x (assign S σ k₀ (e.1 - e.2))))
    (nodePlane e.1 ⊓ nodePlane e.2) T

/-- **The placement of Theorem A** (notes §2.2), with leg parameter `T`: hubs are the points
`⟨(x_k, y)⟩` as subspaces ("at level 1"), legs as in `legA`. -/
noncomputable def placementA (T : ℝ) :
    Placement (Node K m) P (Fin m → K) (ℝ → Submodule K (Vsp K m)) where
  leg := legA S σ k₀ T
  hub := fun k y => subFilt (hubPt (S.x k) y)

lemma legA_gen {a a' : Node K m} (hg : Generic (a - a')) (T : ℝ) :
    legA S σ k₀ T (a, a') = legGen (nodePlane a) (nodePlane a') T := by
  unfold legA; rw [ite_eq_left hg]

lemma legA_one {a a' : Node K m} (hg : ¬ Generic (a - a')) (T : ℝ) :
    legA S σ k₀ T (a, a')
      = legOne (hubPt (S.x (assign S σ k₀ (a - a'))) (a *ᵥ S.x (assign S σ k₀ (a - a'))))
          (hubPt (S.x (assign S σ k₀ (a - a'))) (a' *ᵥ S.x (assign S σ k₀ (a - a'))))
          (nodePlane a ⊓ nodePlane a') T := by
  unfold legA; rw [ite_eq_right hg]

lemma legA_one_swap {a a' : Node K m} (hg : ¬ Generic (a - a')) (T : ℝ) :
    legA S σ k₀ T (a', a)
      = legOne (hubPt (S.x (assign S σ k₀ (a - a'))) (a' *ᵥ S.x (assign S σ k₀ (a - a'))))
          (hubPt (S.x (assign S σ k₀ (a - a'))) (a *ᵥ S.x (assign S σ k₀ (a - a'))))
          (nodePlane a ⊓ nodePlane a') T := by
  have hg' : ¬ Generic (a' - a) := by rw [← neg_sub, generic_neg]; exact hg
  rw [legA_one S σ k₀ hg', ← neg_sub a a', assign_neg, inf_comm]

end Assign

/-- **Prop. 2.1 of the notes / `prop:generic` of the paper**, for the intrinsic distance. For a
generic pair `a, a'` (planes `W = W_a`, `W' = W_{a'}`) and `T > 0`, with `x_e = legGen W W' T` and
`y_e = legGen W' W T`: `d(x_e, y_e) = 2T + 1`, and `d(x_e, h) = d(y_e, h') = √(T² + ½)` for every
point `h ⊂ W` and every point `h' ⊂ W'`. -/
theorem prop_2_1 {a a' : Node K m} (hg : Generic (a - a')) {T : ℝ} (hT : 0 < T) :
    filtDist (legGen (nodePlane a) (nodePlane a') T) (legGen (nodePlane a') (nodePlane a) T)
        = 2 * T + 1
    ∧ (∀ v : Vsp K m, v ≠ 0 → v ∈ nodePlane a →
        filtDist (legGen (nodePlane a) (nodePlane a') T) (subFilt (K ∙ v)) = √(T ^ 2 + 1 / 2))
    ∧ (∀ v : Vsp K m, v ≠ 0 → v ∈ nodePlane a' →
        filtDist (legGen (nodePlane a') (nodePlane a) T) (subFilt (K ∙ v)) = √(T ^ 2 + 1 / 2)) := by
  have hdis := nodePlane_disjoint hg
  exact ⟨(isDistOf_legGen hdis (finrank_nodePlane a) (finrank_nodePlane a') hT).filtDist_eq,
    fun v hv hvW => (isDistOf_legGen_point hdis (finrank_nodePlane a) (finrank_nodePlane a') hT
      hv hvW).filtDist_eq,
    fun v hv hvW => (isDistOf_legGen_point hdis.symm (finrank_nodePlane a') (finrank_nodePlane a) hT
      hv hvW).filtDist_eq⟩

/-! ## The savings -/

section Savings

variable [Fintype K] (S : Slopes K P) (σ : Equiv.Perm P) (k₀ : P) {Y : Type*} (d : Y → Y → ℝ)
  (pt : (ℝ → Submodule K (Vsp K m)) → Y)

/-- The full level of the net `𝒩(q, m, P)`: all pairs of distinct nodes; the merge of class `k`
sends the node `a` to `a x_k ∈ K^m`. -/
noncomputable def netConfig : Config (Node K m) P (Fin m → K) where
  E := Finset.univ.offDiag
  cls := fun k a => a *ᵥ S.x k

lemma netConfig_symm : (netConfig (m := m) S).Symm := by
  intro e he
  simp only [netConfig, Finset.mem_offDiag, Finset.mem_univ, true_and] at he ⊢
  exact fun h => he h.symm

variable {S σ k₀ d pt}

/-- **Generic edges** (Prop. 2.1): for every class the saving is `2T + 1 − 2√(T² + ½)`. -/
theorem saving_gen (hd : Realizes d pt) {T : ℝ} (hT : 0 < T) {a a' : Node K m}
    (hg : Generic (a - a')) (k : P) :
    saving d (netConfig S) ((placementA S σ k₀ T).map pt) k (a, a') = sGen T := by
  have hg' : Generic (a' - a) := by rw [← neg_sub, generic_neg]; exact hg
  have hdis := nodePlane_disjoint hg
  have h1 := hd _ _ _ (isDistOf_legGen hdis (finrank_nodePlane a) (finrank_nodePlane a') hT)
  have h2 := hd _ _ _ (isDistOf_legGen_point hdis (finrank_nodePlane a) (finrank_nodePlane a') hT
    (hub_ne_zero (S.ne_zero k) (a *ᵥ S.x k)) (hubVec_mem a (S.x k)))
  have h3 := hd _ _ _ (isDistOf_legGen_point hdis.symm (finrank_nodePlane a')
    (finrank_nodePlane a) hT (hub_ne_zero (S.ne_zero k) (a' *ᵥ S.x k)) (hubVec_mem a' (S.x k)))
  simp only [saving, Placement.map, placementA, netConfig, Prod.swap, legA_gen S σ k₀ hg,
    legA_gen S σ k₀ hg', hubPt, h1, h2, h3]
  unfold sGen; ring

section RankOne

variable {a a' : Node K m}

omit [Fintype K] in
lemma rk1_facts (hσ : ∀ k, σ k ≠ k) (hne : a ≠ a') :
    (a - a') *ᵥ S.x (assign S σ k₀ (a - a')) ≠ 0 := assign_ne S σ k₀ hσ (sub_ne_zero.mpr hne)

omit [Fintype K] in
lemma rk1_facts' (hσ : ∀ k, σ k ≠ k) (hne : a ≠ a') :
    (a' - a) *ᵥ S.x (assign S σ k₀ (a - a')) ≠ 0 := by
  have := rk1_facts (S := S) (σ := σ) (k₀ := k₀) hσ hne
  rw [← neg_sub a a', neg_mulVec, neg_ne_zero]; exact this

/-- **Rank-one edges, the assigned class**: the saving is `2T − 2√(T² − √2 T + 1)`. -/
theorem saving_one (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) {T : ℝ} (hT : 0 < T) (hne : a ≠ a')
    (hg : ¬ Generic (a - a')) :
    saving d (netConfig S) ((placementA S σ k₀ T).map pt) (assign S σ k₀ (a - a')) (a, a')
      = sOne T := by
  have hb := rk1_facts (S := S) (σ := σ) (k₀ := k₀) hσ hne
  have hb' := rk1_facts' (S := S) (σ := σ) (k₀ := k₀) hσ hne
  have hx := S.ne_zero (assign S σ k₀ (a - a'))
  have hdis := rk1_disjoint hb
  have hI := rk1_disjoint_inter hb
  have hI' : Disjoint (K ∙ ((S.x (assign S σ k₀ (a - a')), a' *ᵥ S.x (assign S σ k₀ (a - a')))
      : Vsp K m) ⊔ K ∙ ((S.x (assign S σ k₀ (a - a')), a *ᵥ S.x (assign S σ k₀ (a - a')))
      : Vsp K m)) (nodePlane a ⊓ nodePlane a') := by rw [sup_comm]; exact hI
  have f1 := finrank_span_singleton (K := K) (hub_ne_zero hx (a *ᵥ S.x (assign S σ k₀ (a - a'))))
  have f2 := finrank_span_singleton (K := K) (hub_ne_zero hx (a' *ᵥ S.x (assign S σ k₀ (a - a'))))
  have h1 := hd _ _ _ (isDistOf_legOne hdis hI f1 f2 hT)
  have h2 := hd _ _ _ (isDistOf_legOne_point hdis hI f1 f2 hT (hub_ne_zero hx _)
    (Submodule.mem_span_singleton_self _))
  have h3 := hd _ _ _ (isDistOf_legOne_point hdis.symm hI' f2 f1 hT (hub_ne_zero hx _)
    (Submodule.mem_span_singleton_self _))
  simp only [saving, Placement.map, placementA, netConfig, Prod.swap, legA_one S σ k₀ hg,
    legA_one_swap S σ k₀ hg, hubPt, h1, h2, h3]
  unfold sOne; ring

/-- **Rank-one edges, every other class**: the saving is `2T − 2√(T² + 1)`. -/
theorem saving_zero (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) {T : ℝ} (hT : 0 < T) (hne : a ≠ a')
    (hg : ¬ Generic (a - a')) {k : P} (hk : k ≠ assign S σ k₀ (a - a')) :
    saving d (netConfig S) ((placementA S σ k₀ T).map pt) k (a, a') = sZero T := by
  have hb := rk1_facts (S := S) (σ := σ) (k₀ := k₀) hσ hne
  have hb' := rk1_facts' (S := S) (σ := σ) (k₀ := k₀) hσ hne
  have hg' : ¬ Generic (a' - a) := by rw [← neg_sub, generic_neg]; exact hg
  have hx := S.ne_zero (assign S σ k₀ (a - a'))
  have hdis := rk1_disjoint hb
  have hI := rk1_disjoint_inter hb
  have hI' : Disjoint (K ∙ ((S.x (assign S σ k₀ (a - a')), a' *ᵥ S.x (assign S σ k₀ (a - a')))
      : Vsp K m) ⊔ K ∙ ((S.x (assign S σ k₀ (a - a')), a *ᵥ S.x (assign S σ k₀ (a - a')))
      : Vsp K m)) (nodePlane a ⊓ nodePlane a') := by rw [sup_comm]; exact hI
  have f1 := finrank_span_singleton (K := K) (hub_ne_zero hx (a *ᵥ S.x (assign S σ k₀ (a - a'))))
  have f2 := finrank_span_singleton (K := K) (hub_ne_zero hx (a' *ᵥ S.x (assign S σ k₀ (a - a'))))
  have hli := S.indep _ _ (Ne.symm hk)
  have h1 := hd _ _ _ (isDistOf_legOne hdis hI f1 f2 hT)
  have h2 := hd _ _ _ (isDistOf_legOne_point_off hdis hI f1 f2 hT
    (hub_ne_zero (S.ne_zero k) (a *ᵥ S.x k)) (rk1_plane_le hg hb (hubVec_mem a (S.x k)))
    (hub_notMem_diff hli _ _))
  have hle : nodePlane a' ≤ K ∙ ((S.x (assign S σ k₀ (a - a')), a' *ᵥ S.x (assign S σ k₀ (a - a')))
      : Vsp K m) ⊔ (nodePlane a ⊓ nodePlane a') := by
    rw [inf_comm]; exact rk1_plane_le hg' hb'
  have h3 := hd _ _ _ (isDistOf_legOne_point_off hdis.symm hI' f2 f1 hT
    (hub_ne_zero (S.ne_zero k) (a' *ᵥ S.x k)) (hle (hubVec_mem a' (S.x k)))
    (hub_notMem_diff hli _ _))
  simp only [saving, Placement.map, placementA, netConfig, Prod.swap, legA_one S σ k₀ hg,
    legA_one_swap S σ k₀ hg, hubPt, h1, h2, h3]
  unfold sZero; ring

end RankOne

/-- **Hub distances**: `δ_k = √2` for every merge (all hubs are distinct points). -/
theorem delta_placementA (hd : Realizes d pt) (hm : 1 ≤ m) (T : ℝ) (k : P) :
    delta d ((placementA S σ k₀ T).map pt) k = √2 := by
  have hf : ∀ p : (Fin m → K) × (Fin m → K),
      d (((placementA S σ k₀ T).map pt).hub k p.1) (((placementA S σ k₀ T).map pt).hub k p.2)
        = if p.1 = p.2 then 0 else √2 := by
    rintro ⟨y, y'⟩
    simp only [Placement.map, placementA, hubPt]
    split_ifs with h
    · subst h; exact hd _ _ _ (isDistOf_subFilt_self _)
    · exact hd _ _ _ (isDistOf_point_point (hub_ne_zero (S.ne_zero k) y)
        (hub_ne_zero (S.ne_zero k) y') (hub_notMem_same (S.ne_zero k) h))
  unfold delta
  simp_rw [hf]
  apply le_antisymm
  · apply ciSup_le
    intro p; split_ifs
    · positivity
    · exact le_refl _
  · have hne : (0 : Fin m → K) ≠ fun _ => 1 := by
      intro h
      have := congrFun h ⟨0, hm⟩
      simp at this
    have hb : BddAbove (Set.range fun p : (Fin m → K) × (Fin m → K) =>
        if p.1 = p.2 then (0 : ℝ) else √2) := (Set.finite_range _).bddAbove
    refine le_ciSup_of_le hb (0, fun _ => 1) ?_
    simp only; rw [ite_eq_right hne]

end Savings

/-! ## The sum over the level -/

section Level

variable [Fintype K] (S : Slopes K P) (σ : Equiv.Perm P) (k₀ : P)

/-- The number of rank-2 matrices `b` (generic partners of a node). -/
noncomputable def nGen (K : Type*) [Field K] [Fintype K] (m : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Node K m => Generic b).card

/-- The number of rank-one matrices `b` assigned to the merge `k`. -/
noncomputable def nOne (m : ℕ) (k : P) : ℕ :=
  (Finset.univ.filter fun b : Node K m => b ≠ 0 ∧ ¬ Generic b ∧ assign S σ k₀ b = k).card

/-- The number of rank-one matrices `b` not assigned to the merge `k`. -/
noncomputable def nZero (m : ℕ) (k : P) : ℕ :=
  (Finset.univ.filter fun b : Node K m => b ≠ 0 ∧ ¬ Generic b ∧ assign S σ k₀ b ≠ k).card

/-- The saving as a function of the difference `b = a − a'`. -/
noncomputable def savB (T : ℝ) (k : P) (b : Node K m) : ℝ :=
  if b = 0 then 0 else if Generic b then sGen T else if assign S σ k₀ b = k then sOne T else sZero T

lemma sum_savB (T : ℝ) (k : P) :
    ∑ b : Node K m, savB S σ k₀ T k b
      = nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T := by
  have h : ∀ b : Node K m, savB S σ k₀ T k b
      = (if Generic b then sGen T else 0)
        + (if b ≠ 0 ∧ ¬ Generic b ∧ assign S σ k₀ b = k then sOne T else 0)
        + (if b ≠ 0 ∧ ¬ Generic b ∧ assign S σ k₀ b ≠ k then sZero T else 0) := by
    intro b
    unfold savB
    by_cases hb : b = 0
    · subst hb
      have : ¬ Generic (0 : Node K m) := fun hg => generic_ne_zero hg rfl
      simp [this]
    · by_cases hg : Generic b
      · simp [hb, hg]
      · by_cases hk : assign S σ k₀ b = k <;> simp [hb, hg, hk]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rfl

variable {S σ k₀} {Y : Type*} {d : Y → Y → ℝ} {pt : (ℝ → Submodule K (Vsp K m)) → Y}

lemma saving_eq_savB (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) {T : ℝ} (hT : 0 < T) (k : P)
    {a a' : Node K m} (hne : a ≠ a') :
    saving d (netConfig S) ((placementA S σ k₀ T).map pt) k (a, a') = savB S σ k₀ T k (a - a') := by
  unfold savB
  rw [ite_eq_right (sub_ne_zero.mpr hne)]
  by_cases hg : Generic (a - a')
  · rw [ite_eq_left hg]; exact saving_gen hd hT hg k
  · rw [ite_eq_right hg]
    by_cases hk : assign S σ k₀ (a - a') = k
    · rw [ite_eq_left hk, ← hk]; exact saving_one hd hσ hT hne hg
    · rw [ite_eq_right hk]; exact saving_zero hd hσ hT hne hg (Ne.symm hk)

/-- The sum of the savings over the full level (ordered pairs). -/
theorem sum_saving (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) {T : ℝ} (hT : 0 < T) (k : P) :
    ∑ e ∈ (netConfig (m := m) S).E, saving d (netConfig S) ((placementA S σ k₀ T).map pt) k e
      = Fintype.card (Node K m)
        * (nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T) := by
  have h1 : ∑ e ∈ (netConfig (m := m) S).E,
      saving d (netConfig S) ((placementA S σ k₀ T).map pt) k e
      = ∑ e ∈ (netConfig (m := m) S).E, savB S σ k₀ T k (e.1 - e.2) := by
    apply Finset.sum_congr rfl
    rintro ⟨a, a'⟩ he
    simp only [netConfig, Finset.mem_offDiag, Finset.mem_univ, true_and] at he
    exact saving_eq_savB hd hσ hT k he
  have h2 : ∑ e ∈ (netConfig (m := m) S).E, savB S σ k₀ T k (e.1 - e.2)
      = ∑ e : Node K m × Node K m, savB S σ k₀ T k (e.1 - e.2) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨a, a'⟩ - he
    simp only [netConfig, Finset.mem_offDiag, Finset.mem_univ, true_and, not_not] at he
    simp [he, savB]
  have h3 : ∀ a : Node K m, ∑ a' : Node K m, savB S σ k₀ T k (a - a')
      = ∑ b : Node K m, savB S σ k₀ T k b :=
    fun a => Equiv.sum_comp (Equiv.subLeft a) (savB S σ k₀ T k)
  rw [h1, h2, Fintype.sum_prod_type]
  simp_rw [h3, sum_savB]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `b_k` of the placement, exactly, at every `T > 0`. -/
theorem bval_placementA (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 1 ≤ m) {T : ℝ}
    (hT : 0 < T) (k : P) :
    bval d (netConfig S) ((placementA S σ k₀ T).map pt) k
      = Fintype.card (Node K m)
        * (nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T) / 2 / √2 := by
  unfold bval
  rw [L_sub_H d _ _ (netConfig_symm S), sum_saving hd hσ hT, delta_placementA hd hm]

end Level

/-! ## Counts and the value -/

section Final

variable [Fintype K] (S : Slopes K P) (σ : Equiv.Perm P) (k₀ : P)

/-- Each merge is the assigned class of at least `g − 1` rank-one matrices: those with kernel
slope `σ⁻¹ k`. (So each merge receives the full saving from at least `E/(g+1)` edges.) -/
lemma nOne_ge (hσ : ∀ k, σ k ≠ k) (k : P) :
    Fintype.card K ^ m - 1 ≤ nOne S σ k₀ m k := by
  have hli := S.indep (σ.symm k) (σ (σ.symm k)) (hσ _).symm
  have hc := card_ker_slope (m := m) hli
  have hsub : (Finset.univ.filter fun b : Node K m => b *ᵥ S.x (σ.symm k) = 0).erase 0
      ⊆ Finset.univ.filter fun b : Node K m => b ≠ 0 ∧ ¬ Generic b ∧ assign S σ k₀ b = k := by
    intro b hb
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨hb.1, ?_, ?_⟩
    · intro hg
      exact S.ne_zero _ (generic_iff_ker.mp hg _ hb.2)
    · rw [assign_of_ker S σ k₀ hb.1 hb.2]; simp
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp), hc] at this
  exact this

lemma numEdges_netConfig :
    numEdges (netConfig (m := m) S)
      = (Fintype.card (Node K m) : ℝ) * ((Fintype.card (Node K m) : ℝ) - 1) / 2 := by
  unfold numEdges netConfig
  simp only
  rw [Finset.offDiag_card, Finset.card_univ]
  have : Fintype.card (Node K m) ≤ Fintype.card (Node K m) * Fintype.card (Node K m) :=
    Nat.le_mul_self _
  rw [Nat.cast_sub this]; push_cast; ring

variable {S σ k₀} {Y : Type*} {d : Y → Y → ℝ} {pt : (ℝ → Submodule K (Vsp K m)) → Y}

/-- **The exact value of `b_k / |E|` at every `T > 0`** (with `g = q^m`):
`(N_gen · sGen T + n₁(k) · sOne T + n₀(k) · sZero T) / (√2 (g² − 1))`. -/
theorem ratio_placementA (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 1 ≤ m) {T : ℝ}
    (hT : 0 < T) (k : P) :
    bval d (netConfig S) ((placementA S σ k₀ T).map pt) k / numEdges (netConfig (m := m) S)
      = (nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T)
        / (√2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1)) := by
  rw [bval_placementA hd hσ hm hT, numEdges_netConfig, card_node]
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hg : (1 : ℝ) < (Fintype.card K : ℝ) ^ m := by
    have : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hq
    exact one_lt_pow₀ this (by omega)
  have h2 : (0 : ℝ) < √2 := by positivity
  have hg2 : (0 : ℝ) < ((Fintype.card K : ℝ) ^ m) ^ 2 - 1 := by nlinarith
  push_cast
  field_simp

/-- **Theorem A, the placement side.** Let `K` be a finite field with `q` elements, `m ≥ 2`,
`g = q^m`, `P` a set of slopes with a fixed-point-free permutation `σ` (a cyclic order; exists iff
`p ≥ 2`). For every distance function `d` realising the apartments of the filtration space of
`V = K² ⊕ K^m` and every `ε > 0`, for all large `T` the placement `placementA T` of the full level
of the net `𝒩(q, m, P)` has value `min_k b_k/|E| > (g − q)/(√2 (g+1)) + 1/(g+1) − ε`. -/
theorem theoremA_placement [Finite P] (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε
      < value d (netConfig S) ((placementA S σ k₀ T).map pt) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq' : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hg : (1 : ℝ) < (Fintype.card K : ℝ) ^ m := one_lt_pow₀ hq' (by omega)
  have hgN : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow _ _ (by omega)
  have hgq : Fintype.card K ≤ Fintype.card K ^ m := Nat.le_self_pow (by omega) _
  -- the limit of each merge
  have hlim : ∀ k : P, Tendsto (fun T : ℝ =>
      (nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T)
        / (√2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1))) atTop
      (𝓝 ((nGen K m * 1 + nOne S σ k₀ m k * √2 + nZero S σ k₀ m k * 0)
        / (√2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1)))) := fun k =>
    (((tendsto_sGen.const_mul _).add (tendsto_sOne.const_mul _)).add
      (tendsto_sZero.const_mul _)).div_const _
  have hge : ∀ k : P, valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
      ≤ (nGen K m * 1 + nOne S σ k₀ m k * √2 + nZero S σ k₀ m k * 0)
        / (√2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1)) := by
    intro k
    have h1 : ((Fintype.card K : ℝ) ^ m - 1) ≤ (nOne S σ k₀ m k : ℝ) := by
      have := nOne_ge (m := m) S σ k₀ hσ k
      have h' : ((Fintype.card K ^ m - 1 : ℕ) : ℝ) ≤ (nOne S σ k₀ m k : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hgN] at h'
      push_cast at h'; exact h'
    have h2 : (nGen K m : ℝ)
        = ((Fintype.card K : ℝ) ^ m - 1) * ((Fintype.card K : ℝ) ^ m - Fintype.card K) := by
      unfold nGen
      rw [card_generic hm, Nat.cast_mul, Nat.cast_sub hgN, Nat.cast_sub hgq]
      push_cast; ring
    have := valA_le_limit (q := Fintype.card K) hg h1
    rw [h2, mul_zero, add_zero]
    exact this
  have hev : ∀ k : P, ∀ᶠ T in atTop, valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε
      < (nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T)
        / (√2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1)) := fun k =>
    (hlim k).eventually (lt_mem_nhds (by linarith [hge k]))
  filter_upwards [eventually_all.mpr hev, eventually_gt_atTop 0] with T hT hT0
  have : Nonempty P := ⟨k₀⟩
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite
    (f := fun k => bval d (netConfig S) ((placementA S σ k₀ T).map pt) k
      / numEdges (netConfig (m := m) S))
  unfold value
  rw [← hk, ratio_placementA hd hσ (by omega) hT0]
  exact hT k

/-- A merge other than the default class `k₀` is the assigned class of **exactly** `g − 1` rank-one
matrices. -/
lemma nOne_eq (hσ : ∀ k, σ k ≠ k) {k : P} (hk : k ≠ k₀) :
    nOne S σ k₀ m k = Fintype.card K ^ m - 1 := by
  have hli := S.indep (σ.symm k) (σ (σ.symm k)) (hσ _).symm
  have hc := card_ker_slope (m := m) hli
  have hset : (Finset.univ.filter fun b : Node K m => b ≠ 0 ∧ ¬ Generic b ∧ assign S σ k₀ b = k)
      = (Finset.univ.filter fun b : Node K m => b *ᵥ S.x (σ.symm k) = 0).erase 0 := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb, -, ha⟩
      refine ⟨hb, ?_⟩
      by_cases h : ∃ j, b *ᵥ S.x j = 0
      · obtain ⟨j, hj⟩ := h
        rw [assign_of_ker S σ k₀ hb hj] at ha
        have : σ.symm k = j := by rw [← ha]; simp
        rw [this]; exact hj
      · rw [assign_of_noker S σ k₀ h] at ha
        exact absurd ha.symm hk
    · rintro ⟨hb, h0⟩
      refine ⟨hb, fun hg => S.ne_zero _ (generic_iff_ker.mp hg _ h0), ?_⟩
      rw [assign_of_ker S σ k₀ hb h0]; simp
  unfold nOne
  rw [hset, Finset.card_erase_of_mem (by simp), hc]

/-- The value of the placement is **strictly below** `(g−q)/(√2(g+1)) + 1/(g+1)` at every finite
`T`: the bound of Theorem A is a supremum over the leg parameter, not a value attained. -/
theorem value_placementA_lt [Finite P] (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 2 ≤ m)
    {T : ℝ} (hT : 0 < T) :
    value d (netConfig S) ((placementA S σ k₀ T).map pt)
      < valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq' : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hg : (1 : ℝ) < (Fintype.card K : ℝ) ^ m := one_lt_pow₀ hq' (by omega)
  have hgN : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow _ _ (by omega)
  have hgq : Fintype.card K ≤ Fintype.card K ^ m := Nat.le_self_pow (by omega) _
  have hbdd : BddBelow (Set.range fun k => bval d (netConfig S) ((placementA S σ k₀ T).map pt) k
      / numEdges (netConfig (m := m) S)) := (Set.finite_range _).bddBelow
  have hv : value d (netConfig S) ((placementA S σ k₀ T).map pt)
      ≤ bval d (netConfig S) ((placementA S σ k₀ T).map pt) (σ k₀)
        / numEdges (netConfig (m := m) S) := ciInf_le hbdd (σ k₀)
  rw [ratio_placementA hd hσ (by omega) hT] at hv
  refine lt_of_le_of_lt hv ?_
  rw [valA_eq_limit hg]
  have h1 : (nOne S σ k₀ m (σ k₀) : ℝ) = (Fintype.card K : ℝ) ^ m - 1 := by
    rw [nOne_eq hσ (hσ k₀), Nat.cast_sub hgN]; push_cast; rfl
  have h2 : (nGen K m : ℝ)
      = ((Fintype.card K : ℝ) ^ m - 1) * ((Fintype.card K : ℝ) ^ m - Fintype.card K) := by
    unfold nGen
    rw [card_generic hm, Nat.cast_mul, Nat.cast_sub hgN, Nat.cast_sub hgq]
    push_cast; ring
  have hden : (0 : ℝ) < √2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1) :=
    mul_pos (by positivity) (by nlinarith)
  apply div_lt_div_of_pos_right _ hden
  rw [← h2, h1]
  have a1 : (nGen K m : ℝ) * sGen T ≤ nGen K m * 1 :=
    mul_le_mul_of_nonneg_left (sGen_lt_one T).le (Nat.cast_nonneg _)
  have a2 : ((Fintype.card K : ℝ) ^ m - 1) * sOne T < ((Fintype.card K : ℝ) ^ m - 1) * √2 :=
    mul_lt_mul_of_pos_left (sOne_lt T) (by linarith)
  have a3 : (nZero S σ k₀ m (σ k₀) : ℝ) * sZero T ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sZero_neg T).le
  linarith

/-- **The value of the placement tends to exactly `(g−q)/(√2(g+1)) + 1/(g+1)` as `T → ∞`.** -/
theorem tendsto_value_placementA [Finite P] (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k)
    (hm : 2 ≤ m) :
    Tendsto (fun T => value d (netConfig S) ((placementA S σ k₀ T).map pt)) atTop
      (𝓝 (valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have := theoremA_placement (S := S) (σ := σ) (k₀ := k₀) hd hσ hm (sub_pos.mpr ha)
    filter_upwards [this] with T hT
    linarith
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (value_placementA_lt hd hσ hm hT).trans ha

end Final

end PortsLean.FiltA
