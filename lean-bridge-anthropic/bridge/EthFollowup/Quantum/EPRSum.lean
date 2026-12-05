/-
# The EPR-sum identity: a sum of `2^u` diagonal amplitudes is ONE amplitude

`research/quantum-lb/notes.md` §2 ("Summing over all `2^u` clauses is still ONE amplitude") and §8
item 3.  Written against the math layer `EthFollowup.Quantum.Circuit` (`Gate`, `Gate.op`,
`circuitOp`, `amplitude`, `twoCount`, `hcount`, `r2 = 1/√2`) and the structural helpers of
`EthFollowup.Quantum.AcceptanceStructural` (`circuitOp_append`, `twoCount_append`,
`hcount_append`, `twoCount_reverse`, `hcount_reverse`).  `sorry`-free, no new axioms.

## Layout
* `E : List (Gate (u + m))` is any circuit, `M = circuitOp E`.  Its register is `Fin (u + m)`:
  the first `u` qubits (`Fin.castAdd m i`) are the **A** (index) qubits, the last `m`
  (`Fin.natAdd u x`) are the "other" qubits.  A basis state is `Fin.append j s` = `|j, s⟩`.
* The big register is `Fin ((u + m) + u)`: `E` is embedded via `Fin.castAdd u` (`liftUC`), and the
  **B** qubits are the `u` fresh qubits at the end, `qB u m i = Fin.natAdd (u + m) i`;
  `qA u m i = Fin.castAdd u (Fin.castAdd m i)`.  A basis state is
  `Fin.append (Fin.append j s) b` = `|j⟩_A |s⟩ |b⟩_B`;  `eprIn u m s = |0^u⟩_A |s⟩ |0^u⟩_B`.
* `eprPrep u m` = for `i = 0, …, u-1`: `H(A_i)`, then `CNOT(A_i → B_i)`;
  `eprPrepDag u m` = its reverse (`H`, `CNOT` are self-inverse and real-symmetric);
  `eprCircuit E = eprPrep u m ++ liftUC u E ++ eprPrepDag u m`.

## Main results
* `eprPrep_col`  (the EPR state):  `Prep |0^u, s, 0^u⟩ = 2^{-u/2} Σ_j |j, s, j⟩`.
* `liftUC_op`    (`lift E` acts as `M ⊗ I_B`):  `⟨x',b'| lift E |x,b⟩ = ⟨x'|M|x⟩ · [b' = b]`.
* `epr_sum`      (**the EPR-sum = trace identity**): for all `s t : Basis m`,
  ```
    Σ_{j ∈ {0,1}^u} ⟨j,t| M |j,s⟩  =  2^u · ⟨0^u_A, t, 0^u_B| Prep† (M ⊗ I_B) Prep |0^u_A, s, 0^u_B⟩
  ```
  i.e. `∑ j, amplitude E (Fin.append j s) (Fin.append j t)
         = 2 ^ u * amplitude (eprCircuit E) (eprIn u m s) (eprIn u m t)`.
* Gate counts:  `twoCount (eprPrep u m) + twoCount (eprPrepDag u m) = 2 * u`, likewise `hcount`;
  `twoCount (eprCircuit E) = twoCount E + 2 * u`, `hcount (eprCircuit E) = hcount E + 2 * u`.
-/
import EthFollowup.Quantum.AcceptanceStructural

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

open scoped BigOperators
open Finset

/-! ### Generic facts: single gates, reversal of a circuit of symmetric gates -/

variable {N : ℕ}


theorem epr_circuitOp_single (g : Gate N) : circuitOp [g] = g.op := by simp [circuitOp]

theorem epr_circuitOp_cons (g : Gate N) (C : List (Gate N)) : circuitOp (g :: C) = circuitOp C * g.op := by
  rw [show g :: C = [g] ++ C from rfl, circuitOp_append, epr_circuitOp_single]

theorem circuitOp_reverse_of_symm (C : List (Gate N)) (h : ∀ g ∈ C, (g.op).transpose = g.op) :
    circuitOp C.reverse = (circuitOp C).transpose := by
  induction C with
  | nil => simp [circuitOp]
  | cons g C ih =>
    rw [List.reverse_cons, circuitOp_append, epr_circuitOp_single, epr_circuitOp_cons, Matrix.transpose_mul,
      h g (List.mem_cons_self ..), ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]

theorem opH_transpose (p : Fin N) : ((Gate.one G1.H p).op).transpose = (Gate.one G1.H p).op := by
  ext s' s
  simp only [Matrix.transpose_apply, Gate.op, Matrix.of_apply]
  have hc : (∀ r, r ≠ p → s r = s' r) ↔ (∀ r, r ≠ p → s' r = s r) :=
    forall_congr' fun r => imp_congr_right fun _ => eq_comm
  simp only [hc]
  cases s p <;> cases s' p <;> simp [G1.mat, bit]

theorem opCX_transpose (p q : Fin N) (h : p ≠ q) : ((Gate.two G2.CNOT p q h).op).transpose = (Gate.two G2.CNOT p q h).op := by
  ext s' s
  simp only [Matrix.transpose_apply, Gate.op, Matrix.of_apply]
  have hc : (∀ r, r ≠ p → r ≠ q → s r = s' r) ↔ (∀ r, r ≠ p → r ≠ q → s' r = s r) :=
    forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ => eq_comm
  simp only [hc]
  cases s p <;> cases s' p <;> cases s q <;> cases s' q <;> simp [G2.mat, bit2]

/-- Set qubits `p` and `q` both to `c`. -/
def eprUpd2 (w : Basis N) (p q : Fin N) (c : Bool) : Basis N :=
  Function.update (Function.update w p c) q c

theorem opH_apply_zero (p : Fin N) (y w : Basis N) (hw : w p = false) :
    (Gate.one G1.H p).op y w = ∑ c : Bool, if y = Function.update w p c then r2 else 0 := by
  simp only [Gate.op, Matrix.of_apply, Function.eq_update_iff, hw, Fintype.sum_bool]
  by_cases hc : ∀ r, r ≠ p → y r = w r
  · simp only [eq_true hc, and_true, ite_true]
    cases y p <;> simp [G1.mat, bit]
  · simp [hc]

theorem opCX_apply_update (p q : Fin N) (h : p ≠ q) (y w : Basis N) (hwq : w q = false) (c : Bool) :
    (Gate.two G2.CNOT p q h).op y (Function.update w p c) = if y = eprUpd2 w p q c then 1 else 0 := by
  by_cases hy : y = eprUpd2 w p q c
  · subst hy
    simp only [eprUpd2, Gate.op, Matrix.of_apply, if_true]
    rw [if_pos (fun r hp hq => by rw [Function.update_of_ne hq])]
    simp only [Function.update_self, Function.update_of_ne h, Function.update_of_ne (Ne.symm h), hwq]
    cases c <;> simp [G2.mat, bit2]
  · rw [if_neg hy]
    simp only [Gate.op, Matrix.of_apply]
    split_ifs with hc
    · have hn : ¬ (y p = c ∧ y q = c) := by
        rintro ⟨h1, h2⟩
        apply hy; funext r
        by_cases hrq : r = q
        · subst hrq; simp [eprUpd2, h2]
        by_cases hrp : r = p
        · subst hrp; simp [eprUpd2, Function.update_of_ne hrq, h1]
        simp only [eprUpd2, Function.update_of_ne hrq, Function.update_of_ne hrp]
        have := hc r hrp hrq
        rwa [Function.update_of_ne hrp] at this
      simp only [Function.update_self, Function.update_of_ne (Ne.symm h), hwq]
      revert hn
      cases y p <;> cases y q <;> cases c <;> simp [G2.mat, bit2]
    · rfl

theorem epr_pair_col (p q : Fin N) (h : p ≠ q) (w : Basis N) (hp : w p = false) (hq : w q = false)
    (z : Basis N) :
    ((Gate.two G2.CNOT p q h).op * (Gate.one G1.H p).op) z w =
      ∑ c : Bool, if z = eprUpd2 w p q c then r2 else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [opH_apply_zero p _ w hp, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, opCX_apply_update p q h z w hq c, ite_mul, one_mul, zero_mul]

/-! ### Preparing `u` EPR pairs on qubit pairs `(a i, b i)` -/

theorem prep_tail_disj {u : ℕ} {a b : Fin (u + 1) → Fin N} (hd : ∀ i i', a i ≠ b i') :
    ∀ i i', Fin.tail a i ≠ Fin.tail b i' := fun i i' => hd i.succ i'.succ

/-- `Prep`: for `i = 0, …, u-1`, `H` on `a i` then `CNOT_{a i → b i}`. -/
def prepPairs : (u : ℕ) → (a b : Fin u → Fin N) → (∀ i i', a i ≠ b i') → List (Gate N)
  | 0, _, _, _ => []
  | u + 1, a, b, hd =>
      [Gate.one G1.H (a 0), Gate.two G2.CNOT (a 0) (b 0) (hd 0 0)] ++
        prepPairs u (Fin.tail a) (Fin.tail b) (prep_tail_disj hd)

/-- Set qubits `a i` and `b i` to `j i` for every `i`. -/
def setPairs : (u : ℕ) → (a b : Fin u → Fin N) → (Fin u → Bool) → Basis N → Basis N
  | 0, _, _, _, w => w
  | u + 1, a, b, j, w => setPairs u (Fin.tail a) (Fin.tail b) (Fin.tail j) (eprUpd2 w (a 0) (b 0) (j 0))

/-- `(Fin k → β) ≃ β × (Fin k → β)` by `Fin.cons`. -/
def eprConsE (k : ℕ) (β : Type*) : β × (Fin k → β) ≃ (Fin (k + 1) → β) where
  toFun p := Fin.cons (α := fun _ => β) p.1 p.2
  invFun o := (o 0, Fin.tail o)
  left_inv p := by simp
  right_inv o := by simp

theorem epr_sum_cons {k : ℕ} {β M : Type*} [Fintype β] [AddCommMonoid M] (f : (Fin (k + 1) → β) → M) :
    ∑ o, f o = ∑ c : β, ∑ o : Fin k → β, f (Fin.cons (α := fun _ => β) c o) := by
  rw [← Fintype.sum_prod_type' (f := fun c o => f (Fin.cons (α := fun _ => β) c o))]
  exact (Fintype.sum_equiv (eprConsE k β) _ _ fun p => rfl).symm

theorem setPairs_cons_eq (u : ℕ) (a b : Fin (u + 1) → Fin N) (c : Bool) (j : Fin u → Bool) (w : Basis N) :
    setPairs (u + 1) a b (Fin.cons (α := fun _ => Bool) c j) w =
      setPairs u (Fin.tail a) (Fin.tail b) j (eprUpd2 w (a 0) (b 0) c) := by
  simp [setPairs]

/-- **The EPR state (column of `Prep`)**: if the `2u` qubits `a i, b i` are distinct and all `0` in
`w`, then `Prep |w⟩ = 2^{-u/2} Σ_j |w[a,b := j,j]⟩`. -/
theorem prepPairs_col : ∀ (u : ℕ) (a b : Fin u → Fin N) (hd : ∀ i i', a i ≠ b i')
    (ha : Function.Injective a) (hb : Function.Injective b)
    (w : Basis N) (hw : ∀ i, w (a i) = false ∧ w (b i) = false) (y : Basis N),
    circuitOp (prepPairs u a b hd) y w = ∑ j : Fin u → Bool, if y = setPairs u a b j w then r2 ^ u else 0
  | 0, a, b, hd, ha, hb, w, hw, y => by
    simp [prepPairs, setPairs, circuitOp, Matrix.one_apply]
  | u + 1, a, b, hd, ha, hb, w, hw, y => by
    rw [prepPairs, circuitOp_append]
    have h2 : circuitOp [Gate.one G1.H (a 0), Gate.two G2.CNOT (a 0) (b 0) (hd 0 0)] =
        (Gate.two G2.CNOT (a 0) (b 0) (hd 0 0)).op * (Gate.one G1.H (a 0)).op := by
      simp [circuitOp]
    rw [h2, Matrix.mul_apply]
    simp_rw [epr_pair_col (a 0) (b 0) (hd 0 0) w (hw 0).1 (hw 0).2, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    rw [epr_sum_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, setPairs_cons_eq]
    have hw' : ∀ i, eprUpd2 w (a 0) (b 0) c (Fin.tail a i) = false ∧
        eprUpd2 w (a 0) (b 0) c (Fin.tail b i) = false := by
      intro i
      have h1 : Fin.tail a i ≠ a 0 := fun h => Fin.succ_ne_zero i (ha h)
      have h2 : Fin.tail a i ≠ b 0 := hd i.succ 0
      have h3 : Fin.tail b i ≠ a 0 := fun h => hd 0 i.succ h.symm
      have h4 : Fin.tail b i ≠ b 0 := fun h => Fin.succ_ne_zero i (hb h)
      simp only [eprUpd2, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h4]
      exact hw i.succ
    rw [prepPairs_col u (Fin.tail a) (Fin.tail b) _ (fun x y h => Fin.succ_injective _ (ha h))
      (fun x y h => Fin.succ_injective _ (hb h)) _ hw' y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem setPairs_other : ∀ (u : ℕ) (a b : Fin u → Fin N) (j : Fin u → Bool) (w : Basis N) (r : Fin N),
    (∀ i, r ≠ a i) → (∀ i, r ≠ b i) → setPairs u a b j w r = w r
  | 0, a, b, j, w, r, _, _ => rfl
  | u + 1, a, b, j, w, r, h1, h2 => by
    rw [setPairs, setPairs_other u (Fin.tail a) (Fin.tail b) _ _ r (fun i => h1 i.succ) (fun i => h2 i.succ), eprUpd2,
      Function.update_of_ne (h2 0), Function.update_of_ne (h1 0)]

theorem setPairs_a : ∀ (u : ℕ) (a b : Fin u → Fin N) (hd : ∀ i i', a i ≠ b i')
    (ha : Function.Injective a) (j : Fin u → Bool) (w : Basis N) (i : Fin u),
    setPairs u a b j w (a i) = j i
  | 0, a, b, hd, ha, j, w, i => i.elim0
  | u + 1, a, b, hd, ha, j, w, i => by
    rw [setPairs]
    induction i using Fin.cases with
    | zero =>
      rw [setPairs_other u (Fin.tail a) (Fin.tail b) _ _ _ (fun i' h => Fin.succ_ne_zero i' (ha h.symm))
        (fun i' h => hd 0 i'.succ h), eprUpd2, Function.update_of_ne (hd 0 0), Function.update_self]
    | succ i =>
      exact setPairs_a u (Fin.tail a) (Fin.tail b) (fun i i' => hd i.succ i'.succ)
        (fun x y h => Fin.succ_injective _ (ha h)) _ _ i

theorem setPairs_b : ∀ (u : ℕ) (a b : Fin u → Fin N) (hd : ∀ i i', a i ≠ b i')
    (hb : Function.Injective b) (j : Fin u → Bool) (w : Basis N) (i : Fin u),
    setPairs u a b j w (b i) = j i
  | 0, a, b, hd, hb, j, w, i => i.elim0
  | u + 1, a, b, hd, hb, j, w, i => by
    rw [setPairs]
    induction i using Fin.cases with
    | zero =>
      rw [setPairs_other u (Fin.tail a) (Fin.tail b) _ _ _ (fun i' h => hd i'.succ 0 h.symm)
        (fun i' h => Fin.succ_ne_zero i' (hb h.symm)), eprUpd2, Function.update_self]
    | succ i =>
      exact setPairs_b u (Fin.tail a) (Fin.tail b) (fun i i' => hd i.succ i'.succ)
        (fun x y h => Fin.succ_injective _ (hb h)) _ _ i

theorem twoCount_prepPairs : ∀ (u : ℕ) (a b : Fin u → Fin N) (hd : ∀ i i', a i ≠ b i'),
    twoCount (prepPairs u a b hd) = u
  | 0, _, _, _ => rfl
  | u + 1, a, b, hd => by
    rw [prepPairs, twoCount_append, twoCount_prepPairs u, show twoCount [Gate.one G1.H (a 0),
      Gate.two G2.CNOT (a 0) (b 0) (hd 0 0)] = 1 from rfl]; ring

theorem hcount_prepPairs : ∀ (u : ℕ) (a b : Fin u → Fin N) (hd : ∀ i i', a i ≠ b i'),
    hcount (prepPairs u a b hd) = u
  | 0, _, _, _ => rfl
  | u + 1, a, b, hd => by
    rw [prepPairs, hcount_append, hcount_prepPairs u, show hcount [Gate.one G1.H (a 0),
      Gate.two G2.CNOT (a 0) (b 0) (hd 0 0)] = 1 from rfl]; ring

theorem prepPairs_transpose : ∀ (u : ℕ) (a b : Fin u → Fin N) (hd : ∀ i i', a i ≠ b i'),
    ∀ g ∈ prepPairs u a b hd, (g.op).transpose = g.op
  | 0, _, _, _ => by simp [prepPairs]
  | u + 1, a, b, hd => by
    intro g hg
    rw [prepPairs, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact opH_transpose _
      · exact opCX_transpose _ _ _
    · exact prepPairs_transpose u _ _ _ g hg

/-! ### Lifting a circuit on `n` qubits to `n + u` qubits (identity on the last `u`) -/

/-- Embed a gate on `n` qubits into `n + u` qubits via `Fin.castAdd u`. -/
def liftU {n : ℕ} (u : ℕ) : Gate n → Gate (n + u)
  | .one g q => .one g (Fin.castAdd u q)
  | .two g a b h => .two g (Fin.castAdd u a) (Fin.castAdd u b)
      (fun hc => h (Fin.castAdd_injective n u hc))

/-- Lift a whole circuit. -/
def liftUC {n : ℕ} (u : ℕ) (C : List (Gate n)) : List (Gate (n + u)) := C.map (liftU u)

/-- The first `n` qubits of a state on `n + u` qubits. -/
def leftPart {n u : ℕ} (y : Basis (n + u)) : Basis n := fun i => y (Fin.castAdd u i)
/-- The last `u` qubits of a state on `n + u` qubits. -/
def rightPart {n u : ℕ} (y : Basis (n + u)) : Basis u := fun i => y (Fin.natAdd n i)

@[simp] theorem leftPart_append {n u : ℕ} (x : Basis n) (b : Basis u) : leftPart (Fin.append x b) = x := by
  funext i; simp [leftPart]
@[simp] theorem rightPart_append {n u : ℕ} (x : Basis n) (b : Basis u) : rightPart (Fin.append x b) = b := by
  funext i; simp [rightPart]

theorem basis_eq_iff_parts {n u : ℕ} (y y' : Basis (n + u)) : y' = y ↔ leftPart y' = leftPart y ∧ rightPart y' = rightPart y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← Fin.append_castAdd_natAdd (f := y'), ← Fin.append_castAdd_natAdd (f := y)]
    exact congrArg₂ Fin.append h1 h2

theorem epr_natAdd_ne_castAdd {n u : ℕ} (i : Fin u) (q : Fin n) : Fin.natAdd n i ≠ Fin.castAdd u q := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem liftU_op {n u : ℕ} (g : Gate n) (y' y : Basis (n + u)) :
    (liftU u g).op y' y = g.op (leftPart y') (leftPart y) * if rightPart y' = rightPart y then 1 else 0 := by
  cases g with
  | one g q =>
    simp only [liftU, Gate.op, Matrix.of_apply]
    have hc : (∀ p, p ≠ Fin.castAdd u q → y' p = y p) ↔
        (∀ p, p ≠ q → leftPart y' p = leftPart y p) ∧ rightPart y' = rightPart y := by
      constructor
      · intro h
        exact ⟨fun p hp => h _ (fun he => hp (Fin.castAdd_injective n u he)),
          funext fun i => h _ (epr_natAdd_ne_castAdd i q)⟩
      · rintro ⟨h1, h2⟩ p hp
        induction p using Fin.addCases with
        | left p => exact h1 p (fun he => hp (he ▸ rfl))
        | right i => exact congrFun h2 i
    by_cases h1 : ∀ p, p ≠ q → leftPart y' p = leftPart y p
    · by_cases h2 : rightPart y' = rightPart y
      · rw [if_pos (hc.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]; rfl
      · rw [if_neg (fun h => h2 (hc.1 h).2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hc.1 h).1), if_neg h1, zero_mul]
  | two g a b h =>
    simp only [liftU, Gate.op, Matrix.of_apply]
    have hc : (∀ p, p ≠ Fin.castAdd u a → p ≠ Fin.castAdd u b → y' p = y p) ↔
        (∀ p, p ≠ a → p ≠ b → leftPart y' p = leftPart y p) ∧ rightPart y' = rightPart y := by
      constructor
      · intro h
        exact ⟨fun p hp hq => h _ (fun he => hp (Fin.castAdd_injective n u he))
          (fun he => hq (Fin.castAdd_injective n u he)),
          funext fun i => h _ (epr_natAdd_ne_castAdd i a) (epr_natAdd_ne_castAdd i b)⟩
      · rintro ⟨h1, h2⟩ p hp hq
        induction p using Fin.addCases with
        | left p => exact h1 p (fun he => hp (he ▸ rfl)) (fun he => hq (he ▸ rfl))
        | right i => exact congrFun h2 i
    by_cases h1 : ∀ p, p ≠ a → p ≠ b → leftPart y' p = leftPart y p
    · by_cases h2 : rightPart y' = rightPart y
      · rw [if_pos (hc.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]; rfl
      · rw [if_neg (fun h => h2 (hc.1 h).2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hc.1 h).1), if_neg h1, zero_mul]

/-- **Lifted `E` acts as `M ⊗ I`**: `⟨x',b'| lift(E) |x,b⟩ = ⟨x'|E|x⟩ · [b' = b]`. -/
theorem liftUC_op {n u : ℕ} (E : List (Gate n)) (y' y : Basis (n + u)) :
    circuitOp (liftUC u E) y' y =
      circuitOp E (leftPart y') (leftPart y) * if rightPart y' = rightPart y then 1 else 0 := by
  induction E generalizing y' y with
  | nil =>
    simp only [liftUC, List.map_nil, circuitOp, List.foldl_nil, Matrix.one_apply, basis_eq_iff_parts y y']
    split_ifs <;> simp_all
  | cons g E ih =>
    rw [show liftUC u (g :: E) = liftU u g :: liftUC u E from rfl, epr_circuitOp_cons, epr_circuitOp_cons,
      Matrix.mul_apply, Matrix.mul_apply, ← (Fin.appendEquiv n u).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : ∀ b : Basis u, (Fin.appendEquiv n u) (x, b) = Fin.append x b := fun b => rfl
    simp only [he, ih, liftU_op, leftPart_append, rightPart_append]
    simp_rw [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ite_self]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]

/-! ### The layout and the main identity -/

/-- A-qubit `i` of the big register `(u + m) + u`: qubit `i` of `E`'s register `Fin (u + m)`. -/
def qA (u m : ℕ) (i : Fin u) : Fin (u + m + u) := Fin.castAdd u (Fin.castAdd m i)

/-- B-qubit `i`: the `i`-th of the `u` fresh qubits appended at the end. -/
def qB (u m : ℕ) (i : Fin u) : Fin (u + m + u) := Fin.natAdd (u + m) i

theorem qA_ne_qB (u m : ℕ) : ∀ i i', qA u m i ≠ qB u m i' := by
  intro i i' h; have := congrArg Fin.val h; simp [qA, qB] at this; omega

theorem qA_inj (u m : ℕ) : Function.Injective (qA u m) := fun i i' h =>
  Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)

theorem qB_inj (u m : ℕ) : Function.Injective (qB u m) := fun i i' h => by
  have := congrArg Fin.val h; simp [qB] at this; exact Fin.ext this

/-- `Prep` in the layout: `H(A_i)` then `CNOT(A_i → B_i)` for `i = 0, …, u-1`  (`u` CNOTs). -/
def eprPrep (u m : ℕ) : List (Gate (u + m + u)) := prepPairs u (qA u m) (qB u m) (qA_ne_qB u m)

/-- `Prep†`: the reversed list (every gate of `Prep` is `H` or `CNOT`, both self-inverse). -/
def eprPrepDag (u m : ℕ) : List (Gate (u + m + u)) := (eprPrep u m).reverse

/-- **The EPR-sum circuit** `Prep ++ lift(E) ++ Prep†` on `(u + m) + u` qubits. -/
def eprCircuit {u m : ℕ} (E : List (Gate (u + m))) : List (Gate (u + m + u)) :=
  eprPrep u m ++ liftUC u E ++ eprPrepDag u m

/-- The basis state `|0^u⟩_A |s⟩ |0^u⟩_B`. -/
def eprIn (u m : ℕ) (s : Basis m) : Basis (u + m + u) :=
  Fin.append (Fin.append (fun _ => false) s) (fun _ => false)

theorem eprIn_zero (u m : ℕ) (s : Basis m) :
    ∀ i, eprIn u m s (qA u m i) = false ∧ eprIn u m s (qB u m i) = false := by
  intro i; simp [eprIn, qA, qB]

theorem setPairs_layout (u m : ℕ) (j : Fin u → Bool) (s : Basis m) :
    setPairs u (qA u m) (qB u m) j (eprIn u m s) = Fin.append (Fin.append j s) j := by
  funext r
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left i =>
      rw [show Fin.castAdd u (Fin.castAdd m i) = qA u m i from rfl,
        setPairs_a _ _ _ (qA_ne_qB u m) (qA_inj u m)]
      simp [qA]
    | right x =>
      rw [setPairs_other]
      · simp [eprIn]
      · intro i h; have := congrArg Fin.val h; simp [qA] at this; omega
      · intro i h; have := congrArg Fin.val h; simp [qB] at this; omega
  | right i =>
    rw [show Fin.natAdd (u + m) i = qB u m i from rfl, setPairs_b _ _ _ (qA_ne_qB u m) (qB_inj u m)]
    simp [qB]

theorem epr_sum_col {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (f v : ι → ℂ) (g : κ → ι)
    (c : ℂ) (hv : ∀ y, v y = ∑ j, if y = g j then c else 0) :
    ∑ y, f y * v y = ∑ j, c * f (g j) := by
  simp_rw [hv, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', mul_comm]

theorem two_pow_mul_r2_sq (u : ℕ) : (2 : ℂ) ^ u * (r2 ^ u * r2 ^ u) = 1 := by
  have h : (2 : ℂ) * (r2 * r2) = 1 := by
    rw [r2, ← mul_inv, ← pow_two, sqrt2_sq]; norm_num
  rw [← mul_pow, ← mul_pow, h, one_pow]

/-- **The EPR-sum = trace identity.**  For any circuit `E` on `u + m` qubits with operator
`M = circuitOp E`, and any basis values `s` (input) and `t` (output) of the other `m` qubits,
```
  Σ_{j ∈ {0,1}^u} ⟨j,t| M |j,s⟩  =  2^u · ⟨0^u_A, t, 0^u_B| Prep† (M ⊗ I_B) Prep |0^u_A, s, 0^u_B⟩,
```
where the right-hand amplitude is ONE amplitude of the circuit `eprCircuit E = Prep ++ lift E ++ Prep†`
on `(u + m) + u` qubits (`Prep` = `H(A_i)`, `CNOT(A_i → B_i)` for each `i`). -/
theorem epr_sum {u m : ℕ} (E : List (Gate (u + m))) (s t : Basis m) :
    ∑ j : Fin u → Bool, amplitude E (Fin.append j s) (Fin.append j t) =
      (2 : ℂ) ^ u * amplitude (eprCircuit E) (eprIn u m s) (eprIn u m t) := by
  have hPd : circuitOp (eprPrepDag u m) = (circuitOp (eprPrep u m)).transpose :=
    circuitOp_reverse_of_symm _ (prepPairs_transpose _ _ _ _)
  have hcol : ∀ w, (∀ i, w (qA u m i) = false ∧ w (qB u m i) = false) → ∀ y,
      circuitOp (eprPrep u m) y w =
        ∑ j, if y = setPairs u (qA u m) (qB u m) j w then r2 ^ u else 0 :=
    fun w hw y => prepPairs_col u _ _ _ (qA_inj u m) (qB_inj u m) w hw y
  unfold amplitude eprCircuit
  rw [circuitOp_append, circuitOp_append, hPd, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, Matrix.mul_apply]
  simp_rw [epr_sum_col _ _ _ _ (hcol _ (eprIn_zero u m s))]
  rw [Finset.sum_congr rfl (fun y' _ => mul_comm _ _), epr_sum_col _ _ _ _ (hcol _ (eprIn_zero u m t))]
  simp only [setPairs_layout, liftUC_op, leftPart_append, rightPart_append]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination -(circuitOp E (Fin.append j t) (Fin.append j s)) * two_pow_mul_r2_sq u


/-- **The EPR state.** `Prep |0^u⟩_A |s⟩ |0^u⟩_B = 2^{-u/2} Σ_j |j⟩_A |s⟩ |j⟩_B`, entrywise:
`⟨y| Prep |0, s, 0⟩ = Σ_j [y = |j, s, j⟩] · (1/√2)^u`. -/
theorem eprPrep_col (u m : ℕ) (s : Basis m) (y : Basis (u + m + u)) :
    circuitOp (eprPrep u m) y (eprIn u m s) =
      ∑ j : Fin u → Bool, if y = Fin.append (Fin.append j s) j then r2 ^ u else 0 := by
  rw [eprPrep, prepPairs_col u _ _ _ (qA_inj u m) (qB_inj u m) _ (eprIn_zero u m s) y]
  simp only [setPairs_layout]

/-- `Prep† = Prep^T` as operators (both `H` and `CNOT` are real symmetric). -/
theorem circuitOp_eprPrepDag (u m : ℕ) :
    circuitOp (eprPrepDag u m) = (circuitOp (eprPrep u m)).transpose :=
  circuitOp_reverse_of_symm _ (prepPairs_transpose _ _ _ _)

/-! ### Gate counts -/

theorem twoCount_liftUC {n : ℕ} (u : ℕ) (C : List (Gate n)) : twoCount (liftUC u C) = twoCount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [show liftUC u (g :: C) = liftU u g :: liftUC u C from rfl, twoCount_cons, twoCount_cons, ih]
    cases g <;> rfl

theorem hcount_liftUC {n : ℕ} (u : ℕ) (C : List (Gate n)) : hcount (liftUC u C) = hcount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [show liftUC u (g :: C) = liftU u g :: liftUC u C from rfl, hcount_cons, hcount_cons, ih]
    cases g with
    | one g q => cases g <;> rfl
    | two g a b h => cases g <;> rfl

theorem twoCount_eprPrep (u m : ℕ) : twoCount (eprPrep u m) = u := twoCount_prepPairs _ _ _ _

theorem hcount_eprPrep (u m : ℕ) : hcount (eprPrep u m) = u := hcount_prepPairs _ _ _ _

theorem twoCount_eprPrepDag (u m : ℕ) : twoCount (eprPrepDag u m) = u := by
  rw [eprPrepDag, twoCount_reverse, twoCount_eprPrep]

theorem hcount_eprPrepDag (u m : ℕ) : hcount (eprPrepDag u m) = u := by
  rw [eprPrepDag, hcount_reverse, hcount_eprPrep]

/-- **The added `Prep` and `Prep†` cost exactly `2u` two-qubit gates** (`u` CNOTs each). -/
theorem twoCount_eprPrep_add_dag (u m : ℕ) :
    twoCount (eprPrep u m) + twoCount (eprPrepDag u m) = 2 * u := by
  rw [twoCount_eprPrep, twoCount_eprPrepDag]; ring

/-- **The added `Prep` and `Prep†` contain exactly `2u` Hadamards.** -/
theorem hcount_eprPrep_add_dag (u m : ℕ) :
    hcount (eprPrep u m) + hcount (eprPrepDag u m) = 2 * u := by
  rw [hcount_eprPrep, hcount_eprPrepDag]; ring

/-- `twoCount (Prep ++ lift E ++ Prep†) = twoCount E + 2u`. -/
theorem twoCount_eprCircuit {u m : ℕ} (E : List (Gate (u + m))) :
    twoCount (eprCircuit E) = twoCount E + 2 * u := by
  rw [eprCircuit, twoCount_append, twoCount_append, twoCount_liftUC, twoCount_eprPrep,
    twoCount_eprPrepDag]; ring

/-- `hcount (Prep ++ lift E ++ Prep†) = hcount E + 2u`. -/
theorem hcount_eprCircuit {u m : ℕ} (E : List (Gate (u + m))) :
    hcount (eprCircuit E) = hcount E + 2 * u := by
  rw [eprCircuit, hcount_append, hcount_append, hcount_liftUC, hcount_eprPrep,
    hcount_eprPrepDag]; ring

end EthFollowup.Quantum
