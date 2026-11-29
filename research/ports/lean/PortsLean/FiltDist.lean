import PortsLean.FiltSpace

/-!
# Theorem A of the barrier paper, layer L3b: the distances used by the placement

Source: `research/sat3/q1-notes.md` §1 (subspaces as filtrations), §2.2 (Prop. 2.1 and the rank-one
edges); `research/sat3/paper-barriers/main.tex` `prop:generic` and the paragraph "Rank-one edges".

The points of the placement are written *intrinsically* (no basis):

* `subFilt U`: the subspace `U` as a filtration, "`U` at level 1, `V` at level 0";
* `leg3 A B α β`: "`A` at level `α`, `B` at level `0`, `V` at level `−β`" (for `A ≤ B`, `α, β > 0`).

For a decomposition `V = A ⊕ R ⊕ B` (hypotheses `Disjoint A B`, `IsCompl (A ⊔ B) R`) the two legs of
an edge are `leg3 A (A ⊔ R) α β` and `leg3 B (B ⊔ R) α β`. Each distance below is obtained by
exhibiting one basis adapted to both filtrations (a common apartment) and applying
`filtDist_stdFilt`; the bases are built from bases of four independent blocks (`exists_basis4`).

* `filtDist_subFilt`: `d(U,U')² = dim(U+U') − dim(U∩U')` (notes §1);
* `dist_point_point`: two distinct points are at distance `√2`;
* `dist_leg_leg`: `d² = (dim A + dim B)(α+β)²`;
* `dist_leg_point`: for a point `h ⊂ A`: `d² = (α−1)² + (dim A − 1)α² + dim B·β²`;
* `dist_leg_point_off`: for a point `p ⊂ A ⊕ R`, `p ⊄ A`: `d² = dim A·α² + 1 + dim B·β²`.
-/

namespace PortsLean.FiltA

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subspace as a filtration: "`U` at level 1, `V` at level 0". -/
noncomputable def subFilt (U : Submodule K V) (s : ℝ) : Submodule K V :=
  if s ≤ 0 then ⊤ else if s ≤ 1 then U else ⊥

/-- The three-step filtration "`A` at level `α`, `B` at level `0`, `V` at level `−β`". -/
noncomputable def leg3 (A B : Submodule K V) (α β s : ℝ) : Submodule K V :=
  if s ≤ -β then ⊤ else if s ≤ 0 then B else if s ≤ α then A else ⊥

section Blocks

variable {ι₁ ι₂ ι₃ ι₄ : Type*}

/-- A level vector that is constant on each of four blocks of indices. -/
def lvl4 (a₁ a₂ a₃ a₄ : ℝ) : ((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄ → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => a₁) (fun _ => a₂)) (fun _ => a₃)) (fun _ => a₄)

/-- The span of the first block of a basis indexed by four blocks. -/
noncomputable def blk1 (f : Basis (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) K V) : Submodule K V :=
  span K (Set.range fun i : ι₁ => f (.inl (.inl (.inl i))))
/-- The span of the second block. -/
noncomputable def blk2 (f : Basis (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) K V) : Submodule K V :=
  span K (Set.range fun i : ι₂ => f (.inl (.inl (.inr i))))
/-- The span of the third block. -/
noncomputable def blk3 (f : Basis (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) K V) : Submodule K V :=
  span K (Set.range fun i : ι₃ => f (.inl (.inr i)))
/-- The span of the fourth block. -/
noncomputable def blk4 (f : Basis (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) K V) : Submodule K V :=
  span K (Set.range fun i : ι₄ => f (.inr i))

/-- The filtration of a blockwise constant level vector, level by level. -/
lemma stdFilt_lvl4 (f : Basis (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) K V) (a₁ a₂ a₃ a₄ s : ℝ) :
    stdFilt f (lvl4 a₁ a₂ a₃ a₄) s
      = (if s ≤ a₁ then blk1 f else ⊥) ⊔ (if s ≤ a₂ then blk2 f else ⊥)
        ⊔ (if s ≤ a₃ then blk3 f else ⊥) ⊔ (if s ≤ a₄ then blk4 f else ⊥) := by
  apply le_antisymm
  · unfold stdFilt
    rw [span_le]
    rintro v ⟨i, hi, rfl⟩
    rcases i with ((i | i) | i) | i
    · have hi' : s ≤ a₁ := hi
      simp only [hi', ↓reduceIte]
      exact mem_sup_left (mem_sup_left (mem_sup_left (subset_span ⟨i, rfl⟩)))
    · have hi' : s ≤ a₂ := hi
      simp only [hi', ↓reduceIte]
      exact mem_sup_left (mem_sup_left (mem_sup_right (subset_span ⟨i, rfl⟩)))
    · have hi' : s ≤ a₃ := hi
      simp only [hi', ↓reduceIte]
      exact mem_sup_left (mem_sup_right (subset_span ⟨i, rfl⟩))
    · have hi' : s ≤ a₄ := hi
      simp only [hi', ↓reduceIte]
      exact mem_sup_right (subset_span ⟨i, rfl⟩)
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · split_ifs with h
      · unfold blk1 stdFilt; rw [span_le]; rintro v ⟨i, rfl⟩
        exact subset_span ⟨_, h, rfl⟩
      · exact bot_le
    · split_ifs with h
      · unfold blk2 stdFilt; rw [span_le]; rintro v ⟨i, rfl⟩
        exact subset_span ⟨_, h, rfl⟩
      · exact bot_le
    · split_ifs with h
      · unfold blk3 stdFilt; rw [span_le]; rintro v ⟨i, rfl⟩
        exact subset_span ⟨_, h, rfl⟩
      · exact bot_le
    · split_ifs with h
      · unfold blk4 stdFilt; rw [span_le]; rintro v ⟨i, rfl⟩
        exact subset_span ⟨_, h, rfl⟩
      · exact bot_le

/-- The Euclidean distance of two blockwise constant level vectors, in the apartment of `f`. -/
theorem isDistOf_lvl4 [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (f : Basis (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) K V) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    IsDistOf (stdFilt f (lvl4 a₁ a₂ a₃ a₄)) (stdFilt f (lvl4 b₁ b₂ b₃ b₄))
      (√(Fintype.card ι₁ * (a₁ - b₁) ^ 2 + Fintype.card ι₂ * (a₂ - b₂) ^ 2
          + Fintype.card ι₃ * (a₃ - b₃) ^ 2 + Fintype.card ι₄ * (a₄ - b₄) ^ 2)) := by
  have h := isDistOf_stdFilt f (lvl4 (ι₁ := ι₁) (ι₂ := ι₂) (ι₃ := ι₃) (ι₄ := ι₄) a₁ a₂ a₃ a₄)
    (lvl4 b₁ b₂ b₃ b₄)
  have e : (∑ i, ((lvl4 a₁ a₂ a₃ a₄ : ((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄ → ℝ) i - lvl4 b₁ b₂ b₃ b₄ i) ^ 2)
      = Fintype.card ι₁ * (a₁ - b₁) ^ 2 + Fintype.card ι₂ * (a₂ - b₂) ^ 2
          + Fintype.card ι₃ * (a₃ - b₃) ^ 2 + Fintype.card ι₄ * (a₄ - b₄) ^ 2 := by
    simp [Fintype.sum_sum_type, lvl4]
  rw [e] at h
  exact h

lemma IsDistOf.congr_r {F G : ℝ → Submodule K V} {r r' : ℝ} (h : IsDistOf F G r) (e : r = r') :
    IsDistOf F G r' := e ▸ h

end Blocks

/-- Every subspace of a finite-dimensional space is spanned by an independent family of
`finrank` vectors. -/
lemma exists_fam [FiniteDimensional K V] (U : Submodule K V) :
    ∃ v : Fin (finrank K U) → V, LinearIndependent K v ∧ span K (Set.range v) = U := by
  let b := Module.finBasis K U
  refine ⟨fun i => (b i : V), ?_, ?_⟩
  · exact b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  · have : (Set.range fun i => (b i : V)) = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

lemma fam_sum {ι ι' : Type*} {v : ι → V} {v' : ι' → V} {U U' : Submodule K V}
    (hv : LinearIndependent K v) (hU : span K (Set.range v) = U)
    (hv' : LinearIndependent K v') (hU' : span K (Set.range v') = U') (hd : Disjoint U U') :
    LinearIndependent K (Sum.elim v v') ∧ span K (Set.range (Sum.elim v v')) = U ⊔ U' := by
  refine ⟨hv.sum_type hv' (by rw [hU, hU']; exact hd), ?_⟩
  rw [Set.Sum.elim_range, span_union, hU, hU']

/-- **A basis adapted to four independent blocks.** If `V = U₁ ⊕ U₂ ⊕ U₃ ⊕ U₄`, there is a basis of
`V` indexed by four blocks whose `j`-th block spans `U_j`. -/
theorem exists_basis4 [FiniteDimensional K V] {U₁ U₂ U₃ U₄ : Submodule K V}
    (h12 : Disjoint U₁ U₂) (h3 : Disjoint (U₁ ⊔ U₂) U₃) (h4 : Disjoint (U₁ ⊔ U₂ ⊔ U₃) U₄)
    (htop : U₁ ⊔ U₂ ⊔ U₃ ⊔ U₄ = ⊤) :
    ∃ f : Basis (((Fin (finrank K U₁) ⊕ Fin (finrank K U₂)) ⊕ Fin (finrank K U₃))
        ⊕ Fin (finrank K U₄)) K V,
      blk1 f = U₁ ∧ blk2 f = U₂ ∧ blk3 f = U₃ ∧ blk4 f = U₄ := by
  obtain ⟨v₁, l₁, s₁⟩ := exists_fam U₁
  obtain ⟨v₂, l₂, s₂⟩ := exists_fam U₂
  obtain ⟨v₃, l₃, s₃⟩ := exists_fam U₃
  obtain ⟨v₄, l₄, s₄⟩ := exists_fam U₄
  obtain ⟨l12, s12⟩ := fam_sum l₁ s₁ l₂ s₂ h12
  obtain ⟨l123, s123⟩ := fam_sum l12 s12 l₃ s₃ h3
  obtain ⟨l, s⟩ := fam_sum l123 s123 l₄ s₄ h4
  refine ⟨Basis.mk l (by rw [s, htop]), ?_, ?_, ?_, ?_⟩
  · simp only [blk1, Basis.coe_mk, Sum.elim_inl]; exact s₁
  · simp only [blk2, Basis.coe_mk, Sum.elim_inl, Sum.elim_inr]; exact s₂
  · simp only [blk3, Basis.coe_mk, Sum.elim_inl, Sum.elim_inr]; exact s₃
  · simp only [blk4, Basis.coe_mk, Sum.elim_inr]; exact s₄

/-- A relative complement: for `h ≤ A` there is `c` with `h ⊕ c = A`. -/
lemma exists_rel_compl {h A : Submodule K V} (hle : h ≤ A) :
    ∃ c : Submodule K V, Disjoint h c ∧ h ⊔ c = A := by
  obtain ⟨c0, hc0⟩ := Submodule.exists_isCompl h
  refine ⟨c0 ⊓ A, hc0.disjoint.mono_right inf_le_left, ?_⟩
  rw [← sup_inf_assoc_of_le c0 hle, hc0.sup_eq_top, top_inf_eq]

lemma finrank_sup_of_disjoint [FiniteDimensional K V] {A B : Submodule K V} (h : Disjoint A B) :
    finrank K ↥(A ⊔ B) = finrank K A + finrank K B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [disjoint_iff.mp h, finrank_bot, add_zero] at this
  exact this

/-! ### Subspaces: `d(U,U')² = dim(U+U') − dim(U∩U')` -/

/-- **Subspace formula** (notes §1): for subspaces as filtrations,
`d(U,U')² = dim(U+U') − dim(U∩U')`. -/
theorem isDistOf_subFilt [FiniteDimensional K V] (U U' : Submodule K V) :
    IsDistOf (subFilt U) (subFilt U')
      (√((finrank K ↥(U ⊔ U') : ℝ) - finrank K ↥(U ⊓ U'))) := by
  obtain ⟨Uc, hd1, hs1⟩ := exists_rel_compl (inf_le_left : U ⊓ U' ≤ U)
  obtain ⟨Uc', hd2, hs2⟩ := exists_rel_compl (inf_le_right : U ⊓ U' ≤ U')
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U ⊔ U')
  have hUc' : Uc' ≤ U' := hs2 ▸ le_sup_right
  have hd3 : Disjoint (U ⊓ U' ⊔ Uc) Uc' := by
    rw [hs1, disjoint_iff_inf_le]
    calc U ⊓ Uc' ≤ (U ⊓ U') ⊓ Uc' := le_inf (le_inf inf_le_left (inf_le_right.trans hUc')) inf_le_right
      _ = ⊥ := disjoint_iff.mp hd2
  have hs3 : U ⊓ U' ⊔ Uc ⊔ Uc' = U ⊔ U' := by
    rw [hs1]
    apply le_antisymm (sup_le le_sup_left (hUc'.trans le_sup_right))
    refine sup_le le_sup_left ?_
    rw [← hs2]
    exact sup_le (inf_le_left.trans le_sup_left) le_sup_right
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_basis4 hd1 hd3 (hs3 ▸ hC.disjoint) (by rw [hs3, hC.sup_eq_top])
  have eU : subFilt U = stdFilt f (lvl4 1 1 0 0) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold subFilt
    split_ifs with c1 c2 c2
    · rw [hs3, hC.sup_eq_top]
    · exact absurd (c1.trans zero_le_one) c2
    · simp [hs1]
    · simp
  have eU' : subFilt U' = stdFilt f (lvl4 1 0 1 0) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold subFilt
    split_ifs with c1 c2 c2
    · rw [hs3, hC.sup_eq_top]
    · exact absurd (c1.trans zero_le_one) c2
    · simp [hs2]
    · simp
  rw [eU, eU']
  refine (isDistOf_lvl4 f 1 1 0 0 1 0 1 0).congr_r ?_
  congr 1
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have e2 := finrank_sup_of_disjoint hd1
  have e3 := finrank_sup_of_disjoint hd2
  rw [hs1] at e2; rw [hs2] at e3
  have e1' : (finrank K ↥(U ⊔ U') : ℝ) + finrank K ↥(U ⊓ U') = finrank K U + finrank K U' := by
    exact_mod_cast e1
  have e2' : (finrank K U : ℝ) = finrank K ↥(U ⊓ U') + finrank K Uc := by exact_mod_cast e2
  have e3' : (finrank K U' : ℝ) = finrank K ↥(U ⊓ U') + finrank K Uc' := by exact_mod_cast e3
  simp only [Fintype.card_fin]
  nlinarith

theorem filtDist_subFilt [FiniteDimensional K V] (U U' : Submodule K V) :
    filtDist (subFilt U) (subFilt U')
      = √((finrank K ↥(U ⊔ U') : ℝ) - finrank K ↥(U ⊓ U')) :=
  (isDistOf_subFilt U U').filtDist_eq

/-- A subspace is at distance `0` from itself. -/
theorem isDistOf_subFilt_self [FiniteDimensional K V] (U : Submodule K V) :
    IsDistOf (subFilt U) (subFilt U) 0 :=
  (isDistOf_subFilt U U).congr_r (by rw [sup_idem, inf_idem, sub_self, Real.sqrt_zero])

/-- **Hub distances**: two distinct points of the projective space are at distance `√2`. -/
theorem isDistOf_point_point [FiniteDimensional K V] {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : w ∉ K ∙ v) : IsDistOf (subFilt (K ∙ v)) (subFilt (K ∙ w)) (√2) := by
  refine (isDistOf_subFilt _ _).congr_r ?_
  have hd : Disjoint (K ∙ v) (K ∙ w) := (Submodule.disjoint_span_singleton' hw).mpr hvw
  rw [finrank_sup_of_disjoint hd, disjoint_iff.mp hd, finrank_bot, finrank_span_singleton hv,
    finrank_span_singleton hw]
  norm_num

theorem dist_point_point [FiniteDimensional K V] {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : w ∉ K ∙ v) : filtDist (subFilt (K ∙ v)) (subFilt (K ∙ w)) = √2 :=
  (isDistOf_point_point hv hw hvw).filtDist_eq

/-! ### Legs -/

section Legs

variable {A R B : Submodule K V}

lemma decomp_AR (hR : IsCompl (A ⊔ B) R) : Disjoint A R := hR.disjoint.mono_left le_sup_left

lemma decomp_ARB (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) : Disjoint (A ⊔ R) B := by
  have h1 : Disjoint (B ⊔ A) R := by rw [sup_comm]; exact hR.disjoint
  exact (hAB.symm.disjoint_sup_right_of_disjoint_sup_left h1).symm

lemma decomp_top (hR : IsCompl (A ⊔ B) R) : A ⊔ R ⊔ B = ⊤ := by
  rw [sup_right_comm]; exact hR.sup_eq_top

lemma decomp_symm (hR : IsCompl (A ⊔ B) R) : IsCompl (B ⊔ A) R := by rw [sup_comm]; exact hR

variable [FiniteDimensional K V]

/-- **Leg–leg distance** (Prop. 2.1, first claim). For `V = A ⊕ R ⊕ B` and `α, β > 0`, the legs
"`A` at `α`, `A ⊕ R` at `0`, `V` at `−β`" and "`B` at `α`, `B ⊕ R` at `0`, `V` at `−β`" are at
distance `√(dim A + dim B)·(α + β)`. -/
theorem isDistOf_leg_leg (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    IsDistOf (leg3 A (A ⊔ R) α β) (leg3 B (B ⊔ R) α β)
      (√(((finrank K A : ℝ) + finrank K B) * (α + β) ^ 2)) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_basis4 (U₄ := ⊥) (decomp_AR hR) (decomp_ARB hAB hR)
    disjoint_bot_right (by rw [sup_bot_eq]; exact decomp_top hR)
  have ex : leg3 A (A ⊔ R) α β = stdFilt f (lvl4 α 0 (-β) 0) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold leg3
    split_ifs <;> first | (exfalso; linarith) | simp [decomp_top hR]
  have ey : leg3 B (B ⊔ R) α β = stdFilt f (lvl4 (-β) 0 α 0) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold leg3
    split_ifs <;> first | (exfalso; linarith) | simp [decomp_top hR, sup_comm]
  rw [ex, ey]
  refine (isDistOf_lvl4 f α 0 (-β) 0 (-β) 0 α 0).congr_r ?_
  congr 1
  simp only [Fintype.card_fin]
  ring

theorem dist_leg_leg (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    filtDist (leg3 A (A ⊔ R) α β) (leg3 B (B ⊔ R) α β)
      = √(((finrank K A : ℝ) + finrank K B) * (α + β) ^ 2) :=
  (isDistOf_leg_leg hAB hR hα hβ).filtDist_eq

/-- **Leg–hub distance** (Prop. 2.1, second claim). For every point `h = ⟨v⟩ ⊂ A`:
`d(leg, h)² = (α − 1)² + (dim A − 1)α² + dim B · β²`. -/
theorem isDistOf_leg_point (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {v : V} (hv : v ≠ 0) (hvA : v ∈ A) :
    IsDistOf (leg3 A (A ⊔ R) α β) (subFilt (K ∙ v))
      (√((α - 1) ^ 2 + ((finrank K A : ℝ) - 1) * α ^ 2 + finrank K B * β ^ 2)) := by
  have hle : K ∙ v ≤ A := (span_singleton_le_iff_mem v A).mpr hvA
  obtain ⟨c, hd, hs⟩ := exists_rel_compl hle
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_basis4 hd (hs ▸ decomp_AR hR)
    (hs ▸ decomp_ARB hAB hR) (by rw [hs]; exact decomp_top hR)
  have ex : leg3 A (A ⊔ R) α β = stdFilt f (lvl4 α α 0 (-β)) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold leg3
    split_ifs <;> first | (exfalso; linarith) | simp [decomp_top hR, hs]
  have eh : subFilt (K ∙ v) = stdFilt f (lvl4 1 0 0 0) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold subFilt
    split_ifs <;> first | (exfalso; linarith) | simp [decomp_top hR, hs]
  rw [ex, eh]
  refine (isDistOf_lvl4 f α α 0 (-β) 1 0 0 0).congr_r ?_
  congr 1
  have e := finrank_sup_of_disjoint hd
  rw [hs, finrank_span_singleton hv] at e
  have e' : (finrank K c : ℝ) = (finrank K A : ℝ) - 1 := by
    have : (finrank K A : ℝ) = 1 + finrank K c := by exact_mod_cast e
    linarith
  simp only [Fintype.card_fin, finrank_span_singleton hv, e']
  ring

theorem dist_leg_point (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {v : V} (hv : v ≠ 0) (hvA : v ∈ A) :
    filtDist (leg3 A (A ⊔ R) α β) (subFilt (K ∙ v))
      = √((α - 1) ^ 2 + ((finrank K A : ℝ) - 1) * α ^ 2 + finrank K B * β ^ 2) :=
  (isDistOf_leg_point hAB hR hα hβ hv hvA).filtDist_eq

/-- **Leg–point distance, point off `A`** (rank-one edges, the classes other than the assigned
one). For a point `p = ⟨v⟩ ⊂ A ⊕ R` with `v ∉ A`: `d(leg, p)² = dim A · α² + 1 + dim B · β²`. -/
theorem isDistOf_leg_point_off (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {v : V} (hv : v ≠ 0) (hvAR : v ∈ A ⊔ R) (hvA : v ∉ A) :
    IsDistOf (leg3 A (A ⊔ R) α β) (subFilt (K ∙ v))
      (√((finrank K A : ℝ) * α ^ 2 + 1 + finrank K B * β ^ 2)) := by
  have hd : Disjoint A (K ∙ v) := (Submodule.disjoint_span_singleton' hv).mpr hvA
  have hle : A ⊔ K ∙ v ≤ A ⊔ R :=
    sup_le le_sup_left ((span_singleton_le_iff_mem v _).mpr hvAR)
  obtain ⟨c, hd', hs⟩ := exists_rel_compl hle
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_basis4 hd hd' (hs ▸ decomp_ARB hAB hR)
    (by rw [hs]; exact decomp_top hR)
  have ex : leg3 A (A ⊔ R) α β = stdFilt f (lvl4 α 0 0 (-β)) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold leg3
    split_ifs <;> first | (exfalso; linarith) | simp [decomp_top hR, hs]
  have eh : subFilt (K ∙ v) = stdFilt f (lvl4 0 1 0 0) := by
    funext s
    rw [stdFilt_lvl4, h1, h2, h3, h4]
    unfold subFilt
    split_ifs <;> first | (exfalso; linarith) | simp [decomp_top hR, hs]
  rw [ex, eh]
  refine (isDistOf_lvl4 f α 0 0 (-β) 0 1 0 0).congr_r ?_
  congr 1
  simp only [Fintype.card_fin, finrank_span_singleton hv]
  ring

theorem dist_leg_point_off (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {v : V} (hv : v ≠ 0) (hvAR : v ∈ A ⊔ R) (hvA : v ∉ A) :
    filtDist (leg3 A (A ⊔ R) α β) (subFilt (K ∙ v))
      = √((finrank K A : ℝ) * α ^ 2 + 1 + finrank K B * β ^ 2) :=
  (isDistOf_leg_point_off hAB hR hα hβ hv hvAR hvA).filtDist_eq

/-- The legs are filtrations in the sense of the notes. -/
theorem isFiltration_leg3 (hAB : Disjoint A B) (hR : IsCompl (A ⊔ B) R) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : IsFiltration (leg3 A (A ⊔ R) α β) := by
  obtain ⟨n, f, x, x', hF, -, -⟩ := isDistOf_leg_leg hAB hR hα hβ
  rw [hF]; exact isFiltration_stdFilt f x

end Legs

/-- Subspaces are filtrations in the sense of the notes. -/
theorem isFiltration_subFilt [FiniteDimensional K V] (U : Submodule K V) :
    IsFiltration (subFilt U) := by
  obtain ⟨n, f, x, x', hF, -, -⟩ := isDistOf_subFilt U U
  rw [hF]; exact isFiltration_stdFilt f x

/-! ### Complements chosen symmetrically -/

/-- A chosen complement of a subspace. -/
noncomputable def someCompl (S : Submodule K V) : Submodule K V :=
  Classical.choose (Submodule.exists_isCompl S)

lemma isCompl_someCompl (S : Submodule K V) : IsCompl S (someCompl S) :=
  Classical.choose_spec (Submodule.exists_isCompl S)

/-- A chosen complement of `S` that contains a given subspace `I` (used when `S ∩ I = 0`). -/
noncomputable def complThrough (S I : Submodule K V) : Submodule K V := I ⊔ someCompl (S ⊔ I)

lemma le_complThrough (S I : Submodule K V) : I ≤ complThrough S I := le_sup_left

lemma isCompl_complThrough {S I : Submodule K V} (h : Disjoint S I) :
    IsCompl S (complThrough S I) := by
  constructor
  · exact h.disjoint_sup_right_of_disjoint_sup_left (isCompl_someCompl (S ⊔ I)).disjoint
  · rw [codisjoint_iff, complThrough, ← sup_assoc]
    exact (isCompl_someCompl (S ⊔ I)).sup_eq_top

/-! ### The two legs of an edge (notes §2.2) -/

section EdgeLegs

variable [FiniteDimensional K V]

/-- The leg of a generic edge at the node with plane `W` (other end `W'`), parameter `T`:
"`W` at level `(1+T)/2`, `W ⊕ R` at level `0`, `V` at level `−T/2`", `R` a complement of `W ⊕ W'`. -/
noncomputable def legGen (W W' : Submodule K V) (T : ℝ) : ℝ → Submodule K V :=
  leg3 W (W ⊔ someCompl (W ⊔ W')) ((1 + T) / 2) (T / 2)

/-- The leg of a rank-one edge at the node whose assigned hub is the point `h` (other end `h'`),
parameter `T`: in a basis `(h, i, r, h')`, with `I = W ∩ W' = ⟨i⟩` and `C ⊇ I` a complement of
`h ⊕ h'`, the point `F^{f,Tu}`, `u = (1,0,…,0,−1)/√2`; intrinsically
"`h` at level `T/√2`, `h ⊕ C` at level `0`, `V` at level `−T/√2`". -/
noncomputable def legOne (h h' I : Submodule K V) (T : ℝ) : ℝ → Submodule K V :=
  leg3 h (h ⊔ complThrough (h ⊔ h') I) (T / √2) (T / √2)

/-- Prop. 2.1: `|x_e y_e| = 2T + 1`. -/
theorem isDistOf_legGen {W W' : Submodule K V} (hd : Disjoint W W') (hW : finrank K W = 2)
    (hW' : finrank K W' = 2) {T : ℝ} (hT : 0 < T) :
    IsDistOf (legGen W W' T) (legGen W' W T) (2 * T + 1) := by
  have h := isDistOf_leg_leg hd (isCompl_someCompl (W ⊔ W')) (α := (1 + T) / 2) (β := T / 2)
    (by linarith) (by linarith)
  unfold legGen
  rw [sup_comm W' W]
  refine h.congr_r ?_
  rw [hW, hW']
  have : (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * ((1 + T) / 2 + T / 2) ^ 2 = (2 * T + 1) ^ 2 := by
    push_cast; ring
  rw [this, Real.sqrt_sq (by linarith)]

/-- Prop. 2.1: `|x_e, h| = √(T² + ½)` for **every** point `h ⊂ W`. -/
theorem isDistOf_legGen_point {W W' : Submodule K V} (hd : Disjoint W W')
    (hW : finrank K W = 2) (hW' : finrank K W' = 2) {T : ℝ} (hT : 0 < T) {v : V} (hv : v ≠ 0)
    (hvW : v ∈ W) : IsDistOf (legGen W W' T) (subFilt (K ∙ v)) (√(T ^ 2 + 1 / 2)) := by
  have h := isDistOf_leg_point hd (isCompl_someCompl (W ⊔ W')) (α := (1 + T) / 2) (β := T / 2)
    (by linarith) (by linarith) hv hvW
  refine h.congr_r ?_
  rw [hW, hW']
  congr 1
  push_cast; ring

/-- Rank-one edge: `|x y| = 2T`. -/
theorem isDistOf_legOne {h h' I : Submodule K V} (hd : Disjoint h h')
    (hI : Disjoint (h ⊔ h') I) (hh : finrank K h = 1) (hh' : finrank K h' = 1) {T : ℝ}
    (hT : 0 < T) : IsDistOf (legOne h h' I T) (legOne h' h I T) (2 * T) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hτ : 0 < T / √2 := by positivity
  have hh0 := isDistOf_leg_leg hd (isCompl_complThrough hI) hτ hτ
  unfold legOne
  rw [sup_comm h' h]
  refine hh0.congr_r ?_
  rw [hh, hh']
  have : (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (T / √2 + T / √2) ^ 2 = (2 * T) ^ 2 := by
    rw [← add_div, div_pow, h2]; push_cast; ring
  rw [this, Real.sqrt_sq (by linarith)]

lemma div_sqrt_two (T : ℝ) : T / √2 = T * √2 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : (√2 : ℝ) ≠ 0 := by positivity
  field_simp; rw [h2]

/-- Rank-one edge, the assigned hub `h`: `|x, h| = √(T² − √2·T + 1)`. -/
theorem isDistOf_legOne_point {h h' I : Submodule K V} (hd : Disjoint h h')
    (hI : Disjoint (h ⊔ h') I) (hh : finrank K h = 1) (hh' : finrank K h' = 1) {T : ℝ}
    (hT : 0 < T) {v : V} (hv : v ≠ 0) (hvh : v ∈ h) :
    IsDistOf (legOne h h' I T) (subFilt (K ∙ v)) (√(T ^ 2 - √2 * T + 1)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hτ : 0 < T / √2 := by positivity
  have hh0 := isDistOf_leg_point hd (isCompl_complThrough hI) hτ hτ hv hvh
  refine hh0.congr_r ?_
  rw [hh, hh', div_sqrt_two]
  congr 1
  push_cast
  linear_combination (T ^ 2 / 2) * h2

/-- Rank-one edge, any other point `p ⊂ h ⊕ I` (`I = W ∩ W'`), `p ≠ h`: `|x, p| = √(T² + 1)`. -/
theorem isDistOf_legOne_point_off {h h' I : Submodule K V} (hd : Disjoint h h')
    (hI : Disjoint (h ⊔ h') I) (hh : finrank K h = 1) (hh' : finrank K h' = 1) {T : ℝ}
    (hT : 0 < T) {v : V} (hv : v ≠ 0) (hvhI : v ∈ h ⊔ I) (hvh : v ∉ h) :
    IsDistOf (legOne h h' I T) (subFilt (K ∙ v)) (√(T ^ 2 + 1)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hτ : 0 < T / √2 := by positivity
  have hh0 := isDistOf_leg_point_off hd (isCompl_complThrough hI) hτ hτ hv
    (sup_le_sup_left (le_complThrough _ _) h hvhI) hvh
  refine hh0.congr_r ?_
  rw [hh, hh', div_sqrt_two]
  congr 1
  push_cast
  linear_combination (T ^ 2 / 2) * h2

end EdgeLegs

end PortsLean.FiltA
