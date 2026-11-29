import Mathlib

/-!
# Theorem A of the barrier paper, layer L2: the net as a geometry of planes over a finite field

Source: `research/sat3/q1-notes.md` §2.1; `research/sat3/paper-barriers/main.tex` §2.2 (`eq:counts`)
and §4.2 (first paragraph).

`K` is a field (finite where counts are taken, `q = |K|`), `m` a natural number, `g = q^m`.

* `Node K m = Matrix (Fin m) (Fin 2) K`: the `g²` nodes `a ∈ Mat_{m×2}(F_q)`;
* `Vsp K m = (Fin 2 → K) × (Fin m → K)`: the space `V = F_q² ⊕ F_q^m`;
* `nodePlane a = {(z, a z)}`: the plane `W_a`, the graph of `a`;
* the hub of class `x` and value `y` is the point `K ∙ (x, y)` of `V`;
* `Generic b`: `b` has rank 2 (`z ↦ b z` injective); an edge `{a, a'}` is generic if `a − a'` is;
* `Slopes K P`: a family of pairwise independent vectors `x k ∈ K²`, `k ∈ P` (representatives of
  `p = |P|` points of `P¹(F_q)`); the merge of class `k` sends `a` to `a x_k`.

Proved: the incidences (`hubVec_mem`, `collinear_iff`, hubs are distinct points), generic planes are
skew (`nodePlane_disjoint`), the rank-one configuration (`rk1_disjoint`, `rk1_disjoint_inter`,
`rk1_plane_le`), and the counts: `card_node` (`g²` nodes), `card_generic`
(`(g−1)(g−q)` generic partners of each node), `card_ker_slope` (`g` matrices with `b x = 0`, so
`g − 1` collinear partners of each node in each class, and each line has `g` nodes),
`evalBij` (`b ↦ (b x, b x')` is a bijection: two lines of different classes meet in one node).
-/

namespace PortsLean.FiltA

open Module Submodule Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The nodes of the net: `m × 2` matrices over `K`. -/
abbrev Node (K : Type*) (m : ℕ) := Matrix (Fin m) (Fin 2) K

/-- The space `V = K² ⊕ K^m`. -/
abbrev Vsp (K : Type*) (m : ℕ) := (Fin 2 → K) × (Fin m → K)

/-- The plane `W_a = {(z, a z) : z ∈ K²}` of the node `a`. -/
def nodePlane (a : Node K m) : Submodule K (Vsp K m) := a.mulVecLin.graph

lemma mem_nodePlane {a : Node K m} {p : Vsp K m} : p ∈ nodePlane a ↔ p.2 = a *ᵥ p.1 := by
  unfold nodePlane; rw [LinearMap.mem_graph_iff]; rfl

/-- The hub of node `a` in class `x`, the point `⟨(x, a x)⟩`, lies on the plane `W_a`. -/
lemma hubVec_mem (a : Node K m) (z : Fin 2 → K) : ((z, a *ᵥ z) : Vsp K m) ∈ nodePlane a :=
  mem_nodePlane.mpr rfl

/-- `b` has rank 2: `z ↦ b z` is injective on `K²`. -/
def Generic (b : Node K m) : Prop := Function.Injective b.mulVec

lemma generic_neg {b : Node K m} : Generic (-b) ↔ Generic b := by
  unfold Generic
  have : (-b).mulVec = fun z => -(b.mulVec z) := by funext z; exact neg_mulVec z b
  rw [this]
  constructor
  · intro h z z' hz; exact h (by simp [hz])
  · intro h z z' hz; exact h (neg_injective hz)

lemma generic_iff_ker {b : Node K m} : Generic b ↔ ∀ z, b *ᵥ z = 0 → z = 0 := by
  unfold Generic
  have := injective_iff_map_eq_zero b.mulVecLin
  rw [Matrix.coe_mulVecLin] at this
  simpa using this

/-- `Generic b` is the paper's `rank b = 2`. -/
lemma generic_iff_rank {b : Node K m} : Generic b ↔ b.rank = 2 := by
  have hrn := b.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn
  constructor
  · intro h
    have : b.mulVecLin.ker = ⊥ := LinearMap.ker_eq_bot.mpr h
    rw [this, finrank_bot] at hrn
    unfold Matrix.rank; omega
  · intro h
    unfold Matrix.rank at h
    have h0 : finrank K b.mulVecLin.ker = 0 := by omega
    have : b.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact LinearMap.ker_eq_bot.mp this

lemma generic_ne_zero {b : Node K m} (h : Generic b) : b ≠ 0 := by
  rintro rfl
  have := generic_iff_ker.mp h (Pi.single 0 1) (by simp)
  have h1 := congrFun this 0
  simp at h1

/-- The planes of a generic pair are skew. -/
lemma nodePlane_disjoint {a a' : Node K m} (h : Generic (a - a')) :
    Disjoint (nodePlane a) (nodePlane a') := by
  rw [Submodule.disjoint_def]
  intro p hp hp'
  rw [mem_nodePlane] at hp hp'
  have h1 : (a - a') *ᵥ p.1 = 0 := by rw [sub_mulVec, ← hp, ← hp', sub_self]
  have h2 := generic_iff_ker.mp h _ h1
  ext1
  · exact h2
  · rw [hp, h2, mulVec_zero]; rfl

/-- Node planes are 2-dimensional. -/
lemma finrank_nodePlane (a : Node K m) : finrank K (nodePlane a) = 2 := by
  unfold nodePlane
  rw [LinearMap.graph_eq_range_prod, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro z z' h
  exact congrArg Prod.fst h

/-! ### Hubs are distinct points -/

lemma hub_ne_zero {x : Fin 2 → K} (hx : x ≠ 0) (y : Fin m → K) : ((x, y) : Vsp K m) ≠ 0 :=
  fun h => hx (congrArg Prod.fst h)

/-- Two hubs of the same class with different values are different points. -/
lemma hub_notMem_same {x : Fin 2 → K} (hx : x ≠ 0) {y y' : Fin m → K} (hy : y ≠ y') :
    ((x, y') : Vsp K m) ∉ K ∙ ((x, y) : Vsp K m) := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h1 : c • x = x := congrArg Prod.fst hc
  have h2 : c • y = y' := congrArg Prod.snd hc
  have hc1 : c = 1 := by
    have : (c - 1) • x = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hx
  rw [hc1, one_smul] at h2
  exact hy h2

/-- Two hubs of different classes are different points. -/
lemma hub_notMem_diff {x x' : Fin 2 → K} (h : LinearIndependent K ![x, x']) (y y' : Fin m → K) :
    ((x', y') : Vsp K m) ∉ K ∙ ((x, y) : Vsp K m) := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h1 : c • x = x' := congrArg Prod.fst hc
  have := (LinearIndependent.pair_iff.mp h) c (-1) (by rw [h1]; simp)
  simp at this

/-- Two nodes lie on a common line of class `x` iff their hubs of class `x` coincide. -/
lemma collinear_iff {x : Fin 2 → K} (hx : x ≠ 0) (a a' : Node K m) :
    a *ᵥ x = a' *ᵥ x ↔ (K ∙ ((x, a *ᵥ x) : Vsp K m)) = K ∙ ((x, a' *ᵥ x) : Vsp K m) := by
  constructor
  · intro h; rw [h]
  · intro h
    by_contra hne
    have := hub_notMem_same hx hne
    rw [h] at this
    exact this (Submodule.mem_span_singleton_self _)

/-! ### Two independent slopes -/

lemma span_pair_top {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) :
    span K {u, w} = ⊤ := by
  have := h.span_eq_top_of_card_eq_finrank' (by simp)
  rw [← this]; congr 1; simp [Set.pair_comm]

lemma exists_coeff {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) (z : Fin 2 → K) :
    ∃ α β : K, α • u + β • w = z := by
  have : z ∈ span K {u, w} := by rw [span_pair_top h]; trivial
  exact Submodule.mem_span_pair.mp this

/-- A matrix killing two independent vectors of `K²` is zero. -/
lemma eq_zero_of_indep {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) (b : Node K m)
    (hu : b *ᵥ u = 0) (hw : b *ᵥ w = 0) : b = 0 := by
  have hz : ∀ z, b *ᵥ z = 0 := by
    intro z
    obtain ⟨α, β, rfl⟩ := exists_coeff h z
    rw [mulVec_add, mulVec_smul, mulVec_smul, hu, hw]; simp
  ext i j
  have := congrFun (hz (Pi.single j 1)) i
  simpa using this

lemma indep_symm {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) :
    LinearIndependent K ![w, u] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h t s (by rw [add_comm]; exact hst)
  exact ⟨this.2, this.1⟩

/-- A family of slopes: pairwise independent vectors of `K²` (representatives of distinct points
of `P¹(K)`). -/
structure Slopes (K : Type*) [Field K] (P : Type*) where
  /-- the representative of the slope `k` -/
  x : P → Fin 2 → K
  ne_zero : ∀ k, x k ≠ 0
  indep : ∀ k l, k ≠ l → LinearIndependent K ![x k, x l]

/-! ### The rank-one configuration -/

section RankOne

variable {a a' : Node K m} {x₁ : Fin 2 → K}

/-- For a pair with `(a − a') x₁ ≠ 0`, the hubs `h = ⟨(x₁, a x₁)⟩` and `h' = ⟨(x₁, a' x₁)⟩` are
different points. -/
lemma rk1_notMem (hb : (a - a') *ᵥ x₁ ≠ 0) :
    ((x₁, a' *ᵥ x₁) : Vsp K m) ∉ K ∙ ((x₁, a *ᵥ x₁) : Vsp K m) := by
  have hx : x₁ ≠ 0 := by rintro rfl; exact hb (mulVec_zero _)
  apply hub_notMem_same hx
  intro h
  apply hb; rw [sub_mulVec, h, sub_self]

lemma rk1_disjoint (hb : (a - a') *ᵥ x₁ ≠ 0) :
    Disjoint (K ∙ ((x₁, a *ᵥ x₁) : Vsp K m)) (K ∙ ((x₁, a' *ᵥ x₁) : Vsp K m)) := by
  have hx : x₁ ≠ 0 := by rintro rfl; exact hb (mulVec_zero _)
  exact (Submodule.disjoint_span_singleton' (hub_ne_zero hx _)).mpr (rk1_notMem hb)

/-- `h`, `h'` and `W_a ∩ W_{a'}` are independent. -/
lemma rk1_disjoint_inter (hb : (a - a') *ᵥ x₁ ≠ 0) :
    Disjoint (K ∙ ((x₁, a *ᵥ x₁) : Vsp K m) ⊔ K ∙ ((x₁, a' *ᵥ x₁) : Vsp K m))
      (nodePlane a ⊓ nodePlane a') := by
  rw [Submodule.disjoint_def]
  intro p hp hI
  obtain ⟨p1, hp1, p2, hp2, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hp1
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hp2
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hI
  rw [mem_nodePlane] at h1 h2
  simp only [Prod.smul_mk, Prod.mk_add_mk, mulVec_add, mulVec_smul] at h1 h2
  have hb' : a *ᵥ x₁ - a' *ᵥ x₁ ≠ 0 := by rwa [← sub_mulVec]
  have e1 : β • (a *ᵥ x₁ - a' *ᵥ x₁) = 0 := by
    rw [smul_sub]; rw [← sub_eq_zero] at h1; rw [← neg_eq_zero, ← h1]; abel
  have e2 : α • (a *ᵥ x₁ - a' *ᵥ x₁) = 0 := by
    rw [smul_sub]; rw [← sub_eq_zero] at h2; rw [← h2]; abel
  have hβ : β = 0 := (smul_eq_zero.mp e1).resolve_right hb'
  have hα : α = 0 := (smul_eq_zero.mp e2).resolve_right hb'
  simp [hα, hβ]

/-- If `a − a'` is not injective and `(a − a') x₁ ≠ 0`, then `W_a = h ⊕ (W_a ∩ W_{a'})`; in
particular `W_a ≤ h ⊔ (W_a ∩ W_{a'})`. -/
lemma rk1_plane_le (hng : ¬ Generic (a - a')) (hb : (a - a') *ᵥ x₁ ≠ 0) :
    nodePlane a ≤ K ∙ ((x₁, a *ᵥ x₁) : Vsp K m) ⊔ (nodePlane a ⊓ nodePlane a') := by
  rw [generic_iff_ker] at hng
  push Not at hng
  obtain ⟨z₀, hz₀, hz₀'⟩ := hng
  have hli : LinearIndependent K ![x₁, z₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun z => (a - a') *ᵥ z) hst
    simp only [mulVec_add, mulVec_smul, hz₀, smul_zero, add_zero, mulVec_zero] at h1
    have hs : s = 0 := (smul_eq_zero.mp h1).resolve_right hb
    rw [hs, zero_smul, zero_add] at hst
    exact ⟨hs, (smul_eq_zero.mp hst).resolve_right hz₀'⟩
  have haz : a *ᵥ z₀ = a' *ᵥ z₀ := by
    rw [sub_mulVec] at hz₀; exact sub_eq_zero.mp hz₀
  intro p hp
  rw [mem_nodePlane] at hp
  obtain ⟨α, β, hαβ⟩ := exists_coeff hli p.1
  have hp' : p = α • ((x₁, a *ᵥ x₁) : Vsp K m) + β • ((z₀, a *ᵥ z₀) : Vsp K m) := by
    ext1
    · simp [hαβ]
    · simp only [Prod.smul_mk, Prod.mk_add_mk]
      rw [hp, ← hαβ, mulVec_add, mulVec_smul, mulVec_smul]
  rw [hp']
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (Submodule.smul_mem _ _ (Submodule.mem_inf.mpr ⟨hubVec_mem a z₀, ?_⟩))
  rw [haz]; exact hubVec_mem a' z₀

end RankOne

/-! ### Counts over a finite field -/

section Counts

variable [Fintype K]


omit [Field K] in
/-- There are `g² = (q^m)²` nodes. -/
lemma card_node [DecidableEq K] : Fintype.card (Node K m) = (Fintype.card K ^ m) ^ 2 := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
  simp [← pow_mul, mul_comm]

/-- For independent `u, w ∈ K²` the map `b ↦ (b u, b w)` is a bijection
`Mat_{m×2}(K) → K^m × K^m`. So every line `{a : a u = y}` has `g` nodes, and two lines of different
classes meet in exactly one node. -/
theorem evalBij [DecidableEq K] {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) :
    Function.Bijective (fun b : Node K m => (b *ᵥ u, b *ᵥ w)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro b b' hbb
    have e1 : b *ᵥ u = b' *ᵥ u := congrArg Prod.fst hbb
    have e2 : b *ᵥ w = b' *ᵥ w := congrArg Prod.snd hbb
    have h1 : (b - b') *ᵥ u = 0 := by rw [sub_mulVec, e1]; exact sub_self _
    have h2 : (b - b') *ᵥ w = 0 := by rw [sub_mulVec, e2]; exact sub_self _
    exact sub_eq_zero.mp (eq_zero_of_indep h _ h1 h2)
  · rw [card_node, Fintype.card_prod, Fintype.card_fun]; simp [sq]

/-- For a slope `u` (with an independent partner `w`) there are exactly `g = q^m` matrices with
`b u = 0`: each node has `g − 1` collinear partners in each class. -/
theorem card_ker_slope [DecidableEq K] {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) :
    (Finset.univ.filter fun b : Node K m => b *ᵥ u = 0).card = Fintype.card K ^ m := by
  have e := Finset.card_bijective (s := Finset.univ.filter fun b : Node K m => b *ᵥ u = 0)
    (t := ({0} : Finset (Fin m → K)) ×ˢ Finset.univ) _ (evalBij (m := m) h)
    (by intro b; simp [eq_comm])
  rw [e, Finset.card_product]; simp

/-- Every line of the net has `g` nodes. -/
theorem card_line [DecidableEq K] {u w : Fin 2 → K} (h : LinearIndependent K ![u, w]) (y : Fin m → K) :
    (Finset.univ.filter fun a : Node K m => a *ᵥ u = y).card = Fintype.card K ^ m := by
  have e := Finset.card_bijective (s := Finset.univ.filter fun b : Node K m => b *ᵥ u = y)
    (t := ({y} : Finset (Fin m → K)) ×ˢ Finset.univ) _ (evalBij (m := m) h)
    (by intro b; simp [eq_comm])
  rw [e, Finset.card_product]; simp

/-- Two lines of different classes meet in exactly one node. -/
theorem existsUnique_meet [DecidableEq K] {u w : Fin 2 → K} (h : LinearIndependent K ![u, w])
    (y y' : Fin m → K) : ∃! a : Node K m, a *ᵥ u = y ∧ a *ᵥ w = y' := by
  obtain ⟨a, ha⟩ := (evalBij (m := m) h).2 (y, y')
  refine ⟨a, ⟨congrArg Prod.fst ha, congrArg Prod.snd ha⟩, ?_⟩
  rintro a' ⟨h1, h2⟩
  exact (evalBij (m := m) h).1 (by simp only; rw [h1, h2, ← ha])

/-- The number of rank-2 matrices: `(g − 1)(g − q)`; each node has that many generic partners. -/
theorem card_generic (hm : 2 ≤ m) [DecidablePred (Generic (K := K) (m := m))] :
    (Finset.univ.filter fun b : Node K m => Generic b).card
      = (Fintype.card K ^ m - 1) * (Fintype.card K ^ m - Fintype.card K) := by
  classical
  have h := card_linearIndependent (K := K) (V := Fin m → K) (k := 2)
    (by rw [Module.finrank_fin_fun]; exact hm)
  rw [Module.finrank_fin_fun, Fin.prod_univ_two] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one] at h
  rw [← h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.piComm fun _ _ => K) ?_
  intro b
  exact Matrix.mulVec_injective_iff

/-- The number of rank-one matrices: `(g − 1)(q + 1)`; each node has that many rank-one
partners, and `(g−1)(g−q) + (q+1)(g−1) = g² − 1`. -/
theorem card_rank_one [DecidableEq K] (hm : 2 ≤ m) [DecidablePred (Generic (K := K) (m := m))] :
    (Finset.univ.filter fun b : Node K m => b ≠ 0 ∧ ¬ Generic b).card
      = (Fintype.card K ^ m - 1) * (Fintype.card K + 1) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Node K m)))
    (fun b : Node K m => Generic b)
  rw [card_generic hm, Finset.card_univ, card_node] at h1
  have h2 : (Finset.univ.filter fun b : Node K m => ¬ Generic b)
      = insert 0 (Finset.univ.filter fun b : Node K m => b ≠ 0 ∧ ¬ Generic b) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hb : b = 0
      · exact Or.inl hb
      · exact Or.inr ⟨hb, h⟩
    · rintro (rfl | h)
      · exact fun hg => generic_ne_zero hg rfl
      · exact h.2
  rw [h2, Finset.card_insert_of_notMem (by simp)] at h1
  have hg1 : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow _ _ (by omega)
  have hgq : Fintype.card K ≤ Fintype.card K ^ m := Nat.le_self_pow (by omega) _
  zify [hg1, hgq] at h1 ⊢
  linear_combination h1

end Counts

end PortsLean.FiltA
