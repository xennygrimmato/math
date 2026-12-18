import EthFollowup.Barriers.Grid33Prices.Prices

/-! Full 3×3 grid. In each direction the pairs containing 0 are
indexed by some false and some true. The remaining pair is none. -/
noncomputable section
namespace CountingRoom.Tulsyan
open Real

abbrev Rect := Bool × Bool × Bool
abbrev Full := Option Rect × Bool
abbrev Wire := Rect × Bool

def pairs : Option Rect → Option Bool × Option Bool
  | none => (none,none)
  | some (true,i,j) => (some i,some j)
  | some (false,true,j) => (some j,none)
  | some (false,false,j) => (none,some j)

def pick : Option Bool → Bool → Fin 3
  | none,b => if b then 2 else 1
  | some i,b => if b then (if i then 2 else 1) else 0

theorem rectangles : Function.Bijective pairs ∧
    (∀ i, pick i false < pick i true) ∧
    (∀ i j : Fin 3, i < j → ∃ k, pick k false = i ∧ pick k true = j) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

/-- true selects the row coordinate. The last two bits index the diagonal
and its end. On one diagonal the two endpoint orderings are reversed. -/
def node (row : Bool) (l : Legs Full) : Fin 3 :=
  if row then pick (pairs l.1.1).1 l.2
  else pick (pairs l.1.1).2 (xor l.1.2 l.2)

def keep (l : Legs Wire) : Legs Full := ((some l.1.1,l.1.2),l.2)
def side (row : Bool) (l : Legs Wire) := node row (keep l)

def hub (z : ℝ) (row : Bool) (i : Fin 3) : Pt :=
  let s : ℝ := if i = 0 then -1 else 1
  if row then (s,z) else (z,s)

def hubs (z : ℝ) (row : Bool) (l : Legs Wire) := hub z row (side row l)
theorem hub_dist (z : ℝ) (row : Bool) : d (hub z row 0) (hub z row 1) = 2 := by
  cases row <;> norm_num [d, hub, Real.sqrt_eq_iff_mul_self_eq]
theorem hub_cases (z : ℝ) (row : Bool) (l : Legs Wire) :
    hubs z row l = hub z row 0 ∨ hubs z row l = hub z row 1 := by
  unfold hubs
  by_cases h : side row l = 0
  · left; rw [h]
  · right; simp [hub, h]

variable {A K : Type} [Fintype A] [DecidableEq A] [Field K]
def extend (a : A) (x : Legs Wire → A) : Legs Full → A
  | ((none,_),_) => a
  | ((some r,k),b) => x ((r,k),b)

def freeze (a : A) (T : ArrayT Full A K) : ArrayT Wire A K :=
  fun x => T (extend a x)

omit [Fintype A] in
theorem freeze_matching (a : A) :
    freeze a (matching Full A K) = matching Wire A K := by
  funext x
  simp only [freeze, matching, Full, Wire, Fintype.prod_prod_type, Fintype.prod_option, extend, ite_true, Finset.prod_const_one, one_mul]
  rfl

/-- Dimensions of the three pairwise bonds, each counted once.
Allowing every table to see the whole bond state only strengthens the result.
We also allow the two nodes 1 and 2 to see each other's external legs.
This includes every factorization across the isolated-node cut. -/
structure Net (row : Bool) (A K : Type) [Field K] where
  dim : Fin 3 → ℕ
  table : ((j : Fin 3) → Fin (dim j)) → Fin 3 → ArrayT Full A K
  locality : ∀ s i x y, (∀ l, (node row l = 0 ↔ i = 0) → x l = y l) → table s i x = table s i y

variable {row : Bool}
/-- The ordinary locality constraint suffices for the relaxed model. -/
def ofLocal (dim : Fin 3 → ℕ)
    (W : ((j : Fin 3) → Fin (dim j)) → Fin 3 → ArrayT Full A K)
    (loc : ∀ s i x y, (∀ l, node row l = i → x l = y l) → W s i x = W s i y) :
    Net row A K where
  dim := dim
  table := W
  locality s i x y h := loc s i x y (fun l hl => h l (by rw [hl]))

abbrev State (N : Net row A K) := (j : Fin 3) → Fin (N.dim j)
def mass (N : Net row A K) : ℕ := ∏ j, N.dim j
def Net.eval (N : Net row A K) : ArrayT Full A K :=
  ∑ s : State N, N.table s 0 * (N.table s 1 * N.table s 2)

omit [Fintype A] [DecidableEq A] in
theorem table_local (z : ℝ) (a : A) (N : Net row A K) (s : State N) (i : Fin 3) :
    LocalAt (hubs z row) (hub z row i) (freeze a (N.table s i)) := by
  intro x y h
  apply N.locality
  rintro ⟨⟨_|r,k⟩,b⟩ he
  · rfl
  · apply h ((r,k),b)
    change hub z row (node row ((some r,k),b)) = hub z row i
    simp only [hub, he]

theorem net_bound (z : ℝ) (P : EP Wire A K) (a : A) (N : Net row A K) :
    P.F (hubs z row) (freeze a N.eval) ≤ mass N := by
  let f := fun s : State N => freeze a (N.table s 0) *
    (freeze a (N.table s 1) * freeze a (N.table s 2))
  have he : freeze a N.eval = ∑ s, f s := by
    funext x
    simp [freeze, Net.eval, Finset.sum_apply, f]
  rw [he, show mass N = (Finset.univ : Finset (State N)).card by
    simp [mass, State, Fintype.card_pi]]
  apply segSum P _ _ _ (hub_dist z row) (hub_cases z row)
  intro s
  apply P.pure _ _ _ _ _ (hub_dist z row) (table_local z a N s 0)
  intro x y h
  have h₂ : hub z row 2 = hub z row 1 := by simp [hub]
  rw [Pi.mul_apply, Pi.mul_apply, table_local z a N s 1 x y h,
    table_local z a N s 2 x y (by rw [h₂]; exact h)]

variable {I : Type} [Fintype I]
def total (N : I → Net row A K) : ℕ := ∑ i, mass (N i)
def groupT (N : I → Net row A K) : ArrayT Full A K := ∑ i, (N i).eval

theorem group_bound (z : ℝ) (P : EP Wire A K) (a : A) (N : I → Net row A K) :
    P.F (hubs z row) (freeze a (groupT N)) ≤ total N := by
  classical
  have h (s : Finset I) : P.F (hubs z row) (freeze a (∑ i ∈ s, (N i).eval)) ≤
      ((∑ i ∈ s, mass (N i) : ℕ) : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp [show freeze a (0 : ArrayT Full A K) = 0 from rfl, P.zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add]
      exact (P.segment _ _ _ (hub_dist z row) (hub_cases z row) _ _).trans
        (add_le_add (net_bound z P a (N i)) ih)
  exact h Finset.univ
end CountingRoom.Tulsyan
