import EthFollowup.Barriers.DecorrelatedGrid33
import EthFollowup.Barriers.Grid33Prices.Theorem

/-! Two-cut bounds in the notation of Grid33.rankSum_ge.
The lower bounds here take an explicit Euclidean price interface. See
bridge/RankBounds.lean for its instantiation. The upper bound is on paper. -/
namespace Grid33.TwoCuts
open Lossy

section
variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem flat_sum {ι : Type*} (s : Finset ι) (T : ι → Tensor K L α) (S : Finset L) :
    flat S (∑ i ∈ s, T i) = ∑ i ∈ s, flat S (T i) := by
  ext
  simp [flat, Finset.sum_apply, Matrix.sum_apply]

/-- Use the same objective and cuts as Grid33.rankSum_ge. -/
theorem group {ι : Type*} (s : Finset ι) (T : ι → Tensor K L α) (hs : ∑ i ∈ s, T i = G) :
    ∃ R C : Tensor K L α, R + C = G ∧
      (flat Srow R).rank + (flat Scol C).rank ≤
        ∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank := by
  classical
  let p i := (flat Srow (T i)).rank ≤ (flat Scol (T i)).rank
  refine ⟨∑ i ∈ s with p i, T i, ∑ i ∈ s with ¬p i, T i, ?_, ?_⟩
  · rw [Finset.sum_filter_add_sum_filter_not, hs]
  rw [flat_sum, flat_sum]
  refine (Nat.add_le_add (Decorrelated.rank_sum_le _ _) (Decorrelated.rank_sum_le _ _)).trans ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : p i
  · simp [h, min_eq_left (show (flat Srow (T i)).rank ≤ _ from h)]
  · simp [h, min_eq_right (le_of_not_ge (show ¬ (flat Srow (T i)).rank ≤ _ from h))]
end

/-- Signs are ordered as --, -+, +-, ++. A minus marks membership in
the singleton side of the corresponding cut. -/
def block (l : L) : ℕ :=
  (if l ∈ Srow then 0 else 2) + (if l ∈ Scol then 0 else 1)

def ends (i : Fin 18) : ℕ × ℕ :=
  let a := block (i, false)
  let b := block (i, true)
  (min a b, max a b)

theorem bundles :
    let es := List.ofFn ends
    es.count (0,3) = 4 ∧ es.count (1,2) = 4 ∧ es.count (1,3) = 4 ∧
    es.count (2,3) = 4 ∧ es.count (3,3) = 2 := by
  decide +kernel

-- Coordinates in millionths. Each tick count rounds a length down.
abbrev Point := ℤ × ℤ
def ticks (a b : Point) : ℕ :=
  Nat.sqrt ((a.1-b.1).natAbs ^ 2 + (a.2-b.2).natAbs ^ 2)

def v : Fin 8 → Point := ![
  (-7750000, -7750000), (875000, -5680000), (5320000, -4560000), (2750000, 950000),
  (2000000, 2000000), (950000, 2750000), (-4560000, 5320000), (-5680000, 875000)]

def terminal (l : L) : Point :=
  let r := decide (l ∈ Srow)
  let c := decide (l ∈ Scol)
  let dr := r != decide (other l ∈ Srow)
  let dc := c != decide (other l ∈ Scol)
  if dr && dc then v (if r then (if c then 0 else 6) else (if c then 2 else 4))
  else if dr then v (if r then 7 else 3)
  else v (if c then 1 else 5)

def hub (row : Bool) (l : L) : Point :=
  if row then (if l ∈ Srow then -1000000 else 1000000, 875000)
  else (875000, if l ∈ Scol then -1000000 else 1000000)

def keptEdges := (List.finRange 18).filter fun i => ends i != (3,3)

def travel (row : Bool) : ℕ :=
  (keptEdges.map fun i =>
    ticks (hub row (i,false)) (terminal (i,false)) +
    ticks (hub row (i,true)) (terminal (i,true)) + 2).sum

set_option maxHeartbeats 4000000 in
theorem certificate :
    (keptEdges.map fun i => ticks (terminal (i,false)) (terminal (i,true))).sum = 178486708 ∧
    travel true = 159834388 ∧ travel false = 159834388 ∧
    (List.ofFn fun i : Fin 8 => ticks (v i) (v (i+1)) + 1).sum = 41648178 := by
  decide +kernel

theorem threshold {L s : ℝ} (hL : 28.86 ≤ L)
    (price : 178.486708 * L ≤ 159.834388 * L + 2*s + 41.648178/2 - 2) :
    9 * L < s := by linarith

open CountingRoom.Tulsyan
noncomputable section

/-- Reverse both coordinate orders, so Grid33's singleton 2 becomes 0.
The order of endpoints is also reversed because edges use increasing rows. -/
def wire : Fin 18 → Full := ![
  (none, false), (some (false,false,true), false), (some (false,true,true), false),
  (some (true,true,true), false), (none, true), (some (false,false,false), false),
  (some (false,true,true), true), (some (true,true,false), false), (some (false,false,true), true),
  (some (false,false,false), true), (some (true,true,true), true), (some (true,true,false), true),
  (some (false,true,false), false), (some (true,false,true), false), (some (false,true,false), true),
  (some (true,false,false), false), (some (true,false,true), true), (some (true,false,false), true)]

def leg (l : L) : Legs Full := (wire l.1, !l.2)
def cut (row : Bool) := if row then Srow else Scol

theorem wire_bijective : Function.Bijective wire := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem cut_eq : ∀ (row : Bool) (l : L),
    l ∈ cut row ↔ CountingRoom.Tulsyan.node row (leg l) = 0 := by
  decide +kernel

variable {A K : Type} [Fintype A] [DecidableEq A] [Field K]

def relabel (T : Tensor K L A) : ArrayT Full A K := fun x => T (x ∘ leg)

omit [Fintype A] in
theorem relabel_G : relabel (G : Tensor K L A) = matching Full A K := by
  funext x
  have he : (∀ l, (x ∘ leg) l = (x ∘ leg) (other l)) ↔
      ∀ e, x (e,false) = x (e,true) := by
    constructor
    · intro h e
      obtain ⟨i,rfl⟩ := wire_bijective.2 e
      exact h (i,true)
    · rintro h ⟨i, b⟩
      cases b
      · exact (h (wire i)).symm
      · exact h (wire i)
  simp only [relabel, G, graphT, matching, Finset.prod_boole, Finset.mem_univ,
    forall_const, he]

private theorem factors {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n K) :
    ∃ (f : Fin M.rank → m → K) (g : Fin M.rank → n → K),
      ∀ i j, M i j = ∑ k, f k i * g k j := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  let V := Submodule.span K (Set.range M.col)
  let B := Module.finBasis K V
  let col (j : n) : V := ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨fun k => (B k).val, fun k j => B.repr (col j) k, ?_⟩
  intro i j
  have h := congrArg (fun v : V => v.val i) (B.sum_repr (col j))
  change (col j).val i = _
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm] using h.symm

/-- One network with trivial bonds for each product in a rank factorization. -/
private def term (row : Bool) (f : ({l // l ∈ cut row} → A) → K)
    (g : ({l // l ∉ cut row} → A) → K) : Net row A K where
  dim _ := 1
  table _ i x := if i = 0 then f (fun l => x (leg l.val))
    else if i = 1 then g (fun l => x (leg l.val)) else 1
  locality := by
    intro _ i x y h
    split
    · rename_i hi
      apply congrArg f
      funext l
      exact h _ (iff_of_true ((cut_eq row l.val).mp l.property) hi)
    · rename_i hi
      split
      · apply congrArg g
        funext l
        exact h _ (iff_of_false (mt (cut_eq row l.val).mpr l.property) hi)
      · rfl

omit [DecidableEq A] in
theorem realize (row : Bool) (T : Tensor K L A) :
    ∃ R : Fin (flat (cut row) T).rank → Net row A K,
      groupT R = relabel T ∧ total R = (flat (cut row) T).rank := by
  obtain ⟨f,g,h⟩ := factors (flat (cut row) T)
  refine ⟨fun k => term row (f k) (g k), ?_, ?_⟩
  · funext x
    have he := h (fun l => x (leg l.val)) (fun l => x (leg l.val))
    simp only [flat, dite_eq_ite, ite_self] at he
    rw [groupT, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he.symm
    unfold Net.eval
    let _ : Unique (State (term row (f k) (g k))) := inferInstanceAs (Unique (Fin 3 → Fin 1))
    rw [Fintype.sum_unique]
    simp [term]
  · simp [total, mass, term]

theorem toNetworks {ι : Type*} (s : Finset ι) (T : ι → Tensor K L A)
    (hs : ∑ i ∈ s, T i = G) :
    ∃ (m n : ℕ) (U : Fin m → Net true A K) (V : Fin n → Net false A K),
      groupT U + groupT V = matching Full A K ∧
      total U + total V ≤ ∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank := by
  obtain ⟨R,C,hG,hcost⟩ := group s T hs
  obtain ⟨U,hu,ru⟩ := realize true R
  obtain ⟨V,hv,rv⟩ := realize false C
  have he : groupT U + groupT V = matching Full A K := by
    rw [hu,hv,← relabel_G,← hG]
    rfl
  exact ⟨_, _, U, V, he, by rw [ru,rv]; exact hcost⟩

/-- Explicit two-cut lower bound at every alphabet size, assuming EP. -/
theorem rankSum_grid [Nonempty A] (P : EP Wire A K)
    {ι : Type*} (s : Finset ι) (T : ι → Tensor K L A) (hs : ∑ i ∈ s, T i = G) :
    coeff * bits A - Real.sqrt (2 * (coeff * bits A) - 1) ≤
      Real.logb 2 (↑(∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank) : ℝ) := by
  obtain ⟨m,n,U,V,he,hcost⟩ := toNetworks s T hs
  refine (grid P U V he).trans ?_
  rcases Nat.eq_zero_or_pos (total U + total V) with hz | hp
  · rw [hz, Nat.cast_zero, Real.logb_zero]
    have h := (Nat.one_le_pow 8 _ (Fintype.card_pos (α := A))).trans (Grid33.rankSum_ge s T hs)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hcost)

/-- The rank-sum statement of Grid33.rankSum_ge with exponent nine,
conditional on the Euclidean price interface and an explicit size threshold. -/
theorem rankSum_nine [Nonempty A] (P : EP Wire A K) (large : 485200000 ≤ Fintype.card A)
    {ι : Type*} (s : Finset ι) (T : ι → Tensor K L A) (hs : ∑ i ∈ s, T i = G) :
    Fintype.card A ^ 9 ≤ ∑ i ∈ s, min (flat Srow (T i)).rank (flat Scol (T i)).rank := by
  obtain ⟨m,n,U,V,he,hcost⟩ := toNetworks s T hs
  exact (nine P U V he large).trans hcost

end
#print axioms group
#print axioms bundles
#print axioms certificate
#print axioms threshold
#print axioms rankSum_grid
#print axioms rankSum_nine
end Grid33.TwoCuts
