import Mathlib

/-!
# Theorem A of the barrier paper, layer L3a: filtrations and their distance

Source: `research/sat3/q1-notes.md` §1 (the space of filtrations, Lemma 1.1, the definition of `d`),
`research/sat3/paper-barriers/main.tex` §4.1 (`lem:filt`).

`K` is any field and `V` any `K`-vector space (finite-dimensional where stated). A *filtration* is a
function `F : ℝ → Submodule K V` (`IsFiltration F`: decreasing, left-continuous, `⊤` far to the left,
`⊥` far to the right). For a basis `f` and a level vector `x`,

  `stdFilt f x s = span {f i | s ≤ x i}`      (the paper's `F^{f,x}_s`).

Proved here, with no hypothesis beyond linear algebra:

* `isFiltration_stdFilt`: `F^{f,x}` is a filtration;
* `finrank_stdFilt_inf` (**Lemma 1.1(b)**): `dim(F^{f,x}_s ∩ F^{f,x'}_{s'}) = #{i | s ≤ x i ∧ s' ≤ x' i}`;
* `sum_eq_of_stdFilt_eq`: hence for two bases adapted to the same pair of filtrations the multisets
  of level pairs agree, and in particular `∑ (x i − x' i)²` agrees
  (**the distance is well defined**);
* `filtDist`: the resulting function on pairs of filtrations (value `0` by convention on pairs
  without a common adapted basis; Lemma 1.1(a), which says there are none, is *not* formalised and
  not needed below), and `filtDist_stdFilt`: `filtDist (F^{f,x}) (F^{f,x'}) = √(∑ (x i − x' i)²)` for
  **every** basis `f`, i.e. every apartment carries its Euclidean metric.

Not proved here: that `filtDist` is a metric (triangle inequality across apartments) and that the
metric space is CAT(0) (Fact 1.2 of the notes: Cone(spherical building) × ℝ).
-/

namespace PortsLean.FiltA

open Module Submodule Filter Topology

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The filtration `F^{f,x}` of a basis `f` and a level vector `x`: `F_s = span {f i | s ≤ x i}`. -/
noncomputable def stdFilt {ι : Type*} (f : Basis ι K V) (x : ι → ℝ) (s : ℝ) : Submodule K V :=
  span K (f '' {i | s ≤ x i})

/-- A filtration in the sense of the notes §1: decreasing, left-continuous, `V` for `s ≪ 0`,
`0` for `s ≫ 0`. -/
structure IsFiltration (F : ℝ → Submodule K V) : Prop where
  antitone : Antitone F
  top : ∃ a, ∀ s, s ≤ a → F s = ⊤
  bot : ∃ b, ∀ s, b < s → F s = ⊥
  leftCont : ∀ s, ∀ᶠ s' in 𝓝[≤] s, F s' = F s

theorem isFiltration_stdFilt {ι : Type*} [Finite ι] (f : Basis ι K V) (x : ι → ℝ) :
    IsFiltration (stdFilt f x) where
  antitone := by
    intro s s' h
    exact span_mono (Set.image_mono fun i (hi : s' ≤ x i) => le_trans h hi)
  top := by
    obtain ⟨a, ha⟩ := (Set.finite_range x).bddBelow
    refine ⟨a, fun s hs => ?_⟩
    have : {i | s ≤ x i} = Set.univ :=
      Set.eq_univ_of_forall fun i => le_trans hs (ha ⟨i, rfl⟩)
    simp [stdFilt, this, f.span_eq]
  bot := by
    obtain ⟨b, hb⟩ := (Set.finite_range x).bddAbove
    refine ⟨b, fun s hs => ?_⟩
    have : {i | s ≤ x i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i (hi : s ≤ x i) =>
        absurd (le_trans hi (hb ⟨i, rfl⟩)) (not_le.mpr hs)
    simp [stdFilt, this]
  leftCont := by
    intro s
    have h : ∀ i, ∀ᶠ s' in 𝓝[≤] s, (s' ≤ x i ↔ s ≤ x i) := by
      intro i
      by_cases hi : s ≤ x i
      · filter_upwards [self_mem_nhdsWithin] with s' hs'
        exact ⟨fun _ => hi, fun _ => le_trans hs' hi⟩
      · rw [not_le] at hi
        filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hi)] with s' hs'
        exact ⟨fun h => absurd h (not_le.mpr hs'), fun h => absurd h (not_le.mpr hi)⟩
    filter_upwards [eventually_all.mpr h] with s' hs'
    have : {i | s' ≤ x i} = {i | s ≤ x i} := Set.ext fun i => hs' i
    simp [stdFilt, this]

/-- Coordinate subspaces of a basis intersect in the coordinate subspace of the intersection. -/
lemma span_image_inf {ι : Type*} (f : Basis ι K V) (A B : Set ι) :
    span K (f '' A) ⊓ span K (f '' B) = span K (f '' (A ∩ B)) := by
  rw [Finsupp.span_image_eq_map_linearCombination, Finsupp.span_image_eq_map_linearCombination,
    Finsupp.span_image_eq_map_linearCombination, Finsupp.supported_inter,
    Submodule.map_inf _ f.linearIndependent]

lemma finrank_span_image {ι : Type*} (f : Basis ι K V) (S : Finset ι) :
    finrank K (span K (f '' (S : Set ι))) = S.card := by
  have hli : LinearIndependent K (fun i : S => f i) :=
    f.linearIndependent.comp _ Subtype.val_injective
  have h := finrank_span_eq_card hli
  have hr : Set.range (fun i : S => f i) = f '' (S : Set ι) := by
    ext v; constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  rw [hr] at h
  simpa using h

/-- **Lemma 1.1(b)** of the notes: in a basis adapted to two filtrations, the number of `i` with
`x i ≥ s` and `x' i ≥ s'` is `dim (F_s ∩ F'_{s'})`. -/
theorem finrank_stdFilt_inf {ι : Type*} [Fintype ι] (f : Basis ι K V) (x x' : ι → ℝ) (s s' : ℝ) :
    finrank K ↥(stdFilt f x s ⊓ stdFilt f x' s')
      = (Finset.univ.filter fun i => s ≤ x i ∧ s' ≤ x' i).card := by
  classical
  unfold stdFilt
  have hset : {i | s ≤ x i} ∩ {i | s' ≤ x' i}
      = ((Finset.univ.filter fun i => s ≤ x i ∧ s' ≤ x' i : Finset ι) : Set ι) := by
    ext i; simp
  rw [span_image_inf, hset]
  exact finrank_span_image f _

/-! ### A finite family of points of `ℝ²` is determined by its quadrant counts -/

/-- Number of points of the multiset in the closed upper-right quadrant at `(s, s')`. -/
noncomputable def quad (M : Multiset (ℝ × ℝ)) (s s' : ℝ) : ℕ := by
  classical exact (M.filter fun p => s ≤ p.1 ∧ s' ≤ p.2).card

lemma quad_cons (a : ℝ × ℝ) (M : Multiset (ℝ × ℝ)) (s s' : ℝ) :
    quad (a ::ₘ M) s s' = (if s ≤ a.1 ∧ s' ≤ a.2 then 1 else 0) + quad M s s' := by
  classical
  unfold quad
  rw [Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

lemma quad_at_maximal {M N : Multiset (ℝ × ℝ)} {a : ℝ × ℝ} (hM : M ≤ N)
    (ha : ∀ p ∈ N, a ≤ p → p = a) : quad M a.1 a.2 = M.count a := by
  classical
  unfold quad
  have : (M.filter fun p => a.1 ≤ p.1 ∧ a.2 ≤ p.2) = M.filter fun p => p = a := by
    apply Multiset.filter_congr
    intro p hp
    constructor
    · intro h; exact ha p (Multiset.mem_of_le hM hp) (Prod.mk_le_mk.mpr h)
    · rintro rfl; exact ⟨le_refl _, le_refl _⟩
  rw [this, Multiset.filter_eq', Multiset.card_replicate]

theorem multiset_eq_of_quad : ∀ (n : ℕ) (M M' : Multiset (ℝ × ℝ)), M.card = n →
    (∀ s s', quad M s s' = quad M' s s') → M = M' := by
  classical
  intro n
  induction n with
  | zero =>
    intro M M' hM h
    rw [Multiset.card_eq_zero] at hM
    subst hM
    symm
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have h1 := h a.1 a.2
    have h2 : 0 < quad M' a.1 a.2 := by
      unfold quad
      rw [Multiset.card_pos_iff_exists_mem]
      exact ⟨a, Multiset.mem_filter.mpr ⟨ha, le_refl _, le_refl _⟩⟩
    have h0 : quad (0 : Multiset (ℝ × ℝ)) a.1 a.2 = 0 := by simp [quad]
    omega
  | succ n ih =>
    intro M M' hM h
    have hne : (M + M').toFinset.Nonempty := by
      have : 0 < M.card := by omega
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp this
      exact ⟨a, by simp [ha]⟩
    obtain ⟨a, ha⟩ := Finset.exists_maximal hne
    have hmax : ∀ p ∈ M + M', a ≤ p → p = a := by
      intro p hp hap
      have hp' : p ∈ (M + M').toFinset := Multiset.mem_toFinset.mpr hp
      exact le_antisymm (ha.2 hp' hap) hap
    have c1 := quad_at_maximal (Multiset.le_add_right M M') hmax
    have c2 := quad_at_maximal (Multiset.le_add_left M' M) hmax
    have hc : M.count a = M'.count a := by rw [← c1, ← c2, h]
    have hmem : a ∈ M + M' := Multiset.mem_toFinset.mp ha.1
    have haM : a ∈ M := by
      rcases Multiset.mem_add.mp hmem with h' | h'
      · exact h'
      · rw [← Multiset.count_pos, hc, Multiset.count_pos]; exact h'
    have haM' : a ∈ M' := by rw [← Multiset.count_pos, ← hc, Multiset.count_pos]; exact haM
    have e1 := Multiset.cons_erase haM
    have e2 := Multiset.cons_erase haM'
    have hcard : (M.erase a).card = n := by
      rw [Multiset.card_erase_of_mem haM, hM]; rfl
    have hq : ∀ s s', quad (M.erase a) s s' = quad (M'.erase a) s s' := by
      intro s s'
      have := h s s'
      rw [← e1, ← e2, quad_cons, quad_cons] at this
      omega
    rw [← e1, ← e2, ih _ _ hcard hq]

lemma quad_map_univ {κ : Type*} [Fintype κ] (r : κ → ℝ × ℝ) (s s' : ℝ) :
    quad (Finset.univ.val.map r) s s'
      = (Finset.univ.filter fun i => s ≤ (r i).1 ∧ s' ≤ (r i).2).card := by
  classical
  unfold quad
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

/-- Two finite families of points of `ℝ²` with the same quadrant counts have the same sums. -/
theorem sum_eq_of_quad {ι ι' : Type*} [Fintype ι] [Fintype ι'] (p : ι → ℝ × ℝ) (p' : ι' → ℝ × ℝ)
    (h : ∀ s s', (Finset.univ.filter fun i => s ≤ (p i).1 ∧ s' ≤ (p i).2).card
      = (Finset.univ.filter fun j => s ≤ (p' j).1 ∧ s' ≤ (p' j).2).card)
    (φ : ℝ × ℝ → ℝ) : ∑ i, φ (p i) = ∑ j, φ (p' j) := by
  classical
  have hM : Finset.univ.val.map p = Finset.univ.val.map p' := by
    apply multiset_eq_of_quad _ _ _ rfl
    intro s s'
    rw [quad_map_univ, quad_map_univ, h]
  have e1 : ∑ i, φ (p i) = ((Finset.univ.val.map p).map φ).sum := by
    rw [Multiset.map_map]; rfl
  have e2 : ∑ j, φ (p' j) = ((Finset.univ.val.map p').map φ).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, hM]

/-- **The distance is well defined.** If two bases `f`, `g` are adapted to the same two filtrations,
with level vectors `x, x'` and `y, y'`, then every symmetric function of the level pairs agrees; in
particular `∑ (x i − x' i)² = ∑ (y j − y' j)²`. -/
theorem sum_eq_of_stdFilt_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] (f : Basis ι K V)
    (g : Basis ι' K V) (x x' : ι → ℝ) (y y' : ι' → ℝ) (h1 : stdFilt f x = stdFilt g y)
    (h2 : stdFilt f x' = stdFilt g y') (φ : ℝ × ℝ → ℝ) :
    ∑ i, φ (x i, x' i) = ∑ j, φ (y j, y' j) := by
  apply sum_eq_of_quad (fun i => (x i, x' i)) (fun j => (y j, y' j))
  intro s s'
  rw [← finrank_stdFilt_inf f, ← finrank_stdFilt_inf g, h1, h2]

/-- `IsDistOf F G r`: some basis is adapted to both `F` and `G`, and `r` is the Euclidean distance of
the two level vectors in it. -/
def IsDistOf (F G : ℝ → Submodule K V) (r : ℝ) : Prop :=
  ∃ (n : ℕ) (f : Basis (Fin n) K V) (x x' : Fin n → ℝ),
    F = stdFilt f x ∧ G = stdFilt f x' ∧ r = √(∑ i, (x i - x' i) ^ 2)

lemma IsDistOf.unique {F G : ℝ → Submodule K V} {r r' : ℝ} (h : IsDistOf F G r)
    (h' : IsDistOf F G r') : r = r' := by
  obtain ⟨n, f, x, x', hF, hG, rfl⟩ := h
  obtain ⟨n', g, y, y', hF', hG', rfl⟩ := h'
  have := sum_eq_of_stdFilt_eq f g x x' y y' (hF ▸ hF') (hG ▸ hG') (fun p => (p.1 - p.2) ^ 2)
  simp only at this
  rw [this]

open Classical in
/-- The distance of the filtration space `𝒞(V)`: the Euclidean distance of the level vectors in a
basis adapted to both filtrations (well defined by `IsDistOf.unique`); `0` by convention if there is
no common adapted basis (by Lemma 1.1(a) of the notes, not formalised, this does not occur for
filtrations of a finite-dimensional space). -/
noncomputable def filtDist (F G : ℝ → Submodule K V) : ℝ :=
  if h : ∃ r, IsDistOf F G r then h.choose else 0

lemma stdFilt_reindex {ι ι' : Type*} (f : Basis ι K V) (e : ι ≃ ι') (x : ι → ℝ) :
    stdFilt (f.reindex e) (x ∘ e.symm) = stdFilt f x := by
  funext s
  unfold stdFilt
  congr 1
  ext v; constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm j, hj, by simp⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨e i, by simpa using hi, by simp⟩

/-- Every basis `f` is adapted to `F^{f,x}` and `F^{f,x'}` (they lie in the apartment of `f`), with
Euclidean distance of the level vectors. -/
theorem isDistOf_stdFilt {ι : Type*} [Fintype ι] (f : Basis ι K V) (x x' : ι → ℝ) :
    IsDistOf (stdFilt f x) (stdFilt f x') (√(∑ i, (x i - x' i) ^ 2)) := by
  refine ⟨Fintype.card ι, f.reindex (Fintype.equivFin ι), x ∘ (Fintype.equivFin ι).symm,
    x' ∘ (Fintype.equivFin ι).symm, (stdFilt_reindex _ _ _).symm, (stdFilt_reindex _ _ _).symm, ?_⟩
  congr 1
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => (x i - x' i) ^ 2).symm

/-- If some common adapted basis gives distance `r`, then `filtDist F G = r`. -/
theorem IsDistOf.filtDist_eq {F G : ℝ → Submodule K V} {r : ℝ} (hex : IsDistOf F G r) :
    filtDist F G = r := by
  classical
  have h : ∃ r, IsDistOf F G r := ⟨_, hex⟩
  unfold filtDist
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.unique hex

/-- **Apartments are Euclidean.** For every basis `f` (any finite index type) and level vectors
`x, x'`: `filtDist (F^{f,x}) (F^{f,x'}) = √(∑ (x i − x' i)²)`. -/
theorem filtDist_stdFilt {ι : Type*} [Fintype ι] (f : Basis ι K V) (x x' : ι → ℝ) :
    filtDist (stdFilt f x) (stdFilt f x') = √(∑ i, (x i - x' i) ^ 2) :=
  (isDistOf_stdFilt f x x').filtDist_eq

lemma filtDist_nonneg (F G : ℝ → Submodule K V) : 0 ≤ filtDist F G := by
  classical
  unfold filtDist
  split_ifs with h
  · obtain ⟨n, f, x, x', -, -, hr⟩ := h.choose_spec
    rw [hr]; exact Real.sqrt_nonneg _
  · exact le_refl _

lemma filtDist_comm (F G : ℝ → Submodule K V) : filtDist F G = filtDist G F := by
  classical
  have key : ∀ (F G : ℝ → Submodule K V) r, IsDistOf F G r → IsDistOf G F r := by
    rintro F G r ⟨n, f, x, x', hF, hG, hr⟩
    refine ⟨n, f, x', x, hG, hF, ?_⟩
    rw [hr]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold filtDist
  by_cases h : ∃ r, IsDistOf F G r
  · have h' : ∃ r, IsDistOf G F r := ⟨_, key _ _ _ h.choose_spec⟩
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    exact (key _ _ _ h.choose_spec).unique h'.choose_spec
  · have h' : ¬ ∃ r, IsDistOf G F r := fun ⟨r, hr⟩ => h ⟨r, key _ _ _ hr⟩
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

lemma filtDist_self_stdFilt {ι : Type*} [Fintype ι] (f : Basis ι K V) (x : ι → ℝ) :
    filtDist (stdFilt f x) (stdFilt f x) = 0 := by
  rw [filtDist_stdFilt]; simp

end PortsLean.FiltA
