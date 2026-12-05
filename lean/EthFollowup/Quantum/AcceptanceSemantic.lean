/-
# The acceptance probability is one amplitude (semantic layer)

Companion of `AcceptanceStructural.lean` (which defines `C' = accCircuit C f = liftC C ++ [CNOT_{f→r}]
++ dagC C` on one extra readout qubit `r = Fin.last n` and proves its gate counts).  This file proves,
`sorry`-free, the semantic equality

    amplitude (accCircuit C f) (ext0 x) (ext1 x) = pacc C f x       (`acceptance_eq_amplitude`)

i.e. `⟨x,1| C† · CNOT_{f→r} · C |x,0⟩ = Σ_{y : y f = 1} |⟨y|C|x⟩|²`.

## Proof
* L1 `circuitOp_liftC`: `circuitOp (liftC C) = liftM (circuitOp C)` (`M ⊗ I` on the readout qubit),
  gate by gate (`op_liftGate`) and multiplicativity of `liftM` (`liftM_mul`, `liftM_one`).
* L2 `circuitOp_dagC`: `circuitOp (dagC C) = (circuitOp (liftC C))ᴴ`, from `circuitOp (dagGate g) =
  (g.op)ᴴ` (`circuitOp_dagGate`; `CS† = CS·CZ` via diagonal matrices) and `Matrix.conjTranspose_mul`.
* L3 `cnot_readout`: the entries of `CNOT_{f→r}` in the `Fin.snoc` basis.
* Assembly: two `Matrix.mul_apply` expansions over `Basis (n+1)` split by `sum_basis_snoc`, and
  `Complex.normSq_eq_conj_mul_self`.

`if_pos`/`if_neg` are used for compatibility with the older toolchain (they are deprecated, but
present, in the newer one), hence `linter.deprecated` is switched off.
-/
import EthFollowup.Quantum.AcceptanceStructural

set_option linter.deprecated false

namespace EthFollowup.Quantum

open scoped BigOperators
open Matrix


/-! ### Splitting off the readout qubit -/

/-- `Basis (n+1) ≃ Basis n × Bool`, splitting off the readout qubit `Fin.last n`. -/
def basisEquiv (n : ℕ) : Basis (n + 1) ≃ Basis n × Bool where
  toFun s := (Fin.init s, s (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv s := Fin.snoc_init_self s
  right_inv p := by simp [Fin.init_snoc]

/-- A sum over `Basis (n+1)` is a double sum over the first `n` qubits and the readout bit. -/
theorem sum_basis_snoc {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Basis (n + 1) → M) :
    ∑ s, g s = ∑ z : Basis n, ∑ b : Bool, g (Fin.snoc z b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (basisEquiv n) _ _ (fun s => by simp [basisEquiv, Fin.snoc_init_self])

/-- `M ⊗ I` on `Basis (n+1)`: `M` on the first `n` qubits, the identity on the readout qubit. -/
noncomputable def liftM {n : ℕ} (M : Matrix (Basis n) (Basis n) ℂ) :
    Matrix (Basis (n + 1)) (Basis (n + 1)) ℂ :=
  Matrix.of fun s' s => if s' (Fin.last n) = s (Fin.last n) then M (Fin.init s') (Fin.init s) else 0

theorem liftM_snoc {n : ℕ} (M : Matrix (Basis n) (Basis n) ℂ) (y x : Basis n) (b b' : Bool) :
    liftM M (Fin.snoc y b) (Fin.snoc x b') = if b = b' then M y x else 0 := by
  simp [liftM, Fin.init_snoc]

theorem liftM_mul {n : ℕ} (A B : Matrix (Basis n) (Basis n) ℂ) :
    liftM (A * B) = liftM A * liftM B := by
  ext s' s
  rw [Matrix.mul_apply, sum_basis_snoc]
  simp only [liftM, Matrix.of_apply, Fin.init_snoc, Fin.snoc_last, Matrix.mul_apply]
  by_cases h : s' (Fin.last n) = s (Fin.last n)
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_bool]; cases hs : s (Fin.last n) <;> simp
  · simp only [h, ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun z _ => ?_
    rw [Fintype.sum_bool]
    cases hs : s (Fin.last n) <;> cases hs' : s' (Fin.last n) <;> simp_all

theorem liftM_one {n : ℕ} : liftM (1 : Matrix (Basis n) (Basis n) ℂ) = 1 := by
  ext s' s
  rw [← Fin.snoc_init_self s', ← Fin.snoc_init_self s, liftM_snoc, Matrix.one_apply, Matrix.one_apply]
  by_cases hb : s' (Fin.last n) = s (Fin.last n)
  · by_cases hz : Fin.init s' = Fin.init s
    · simp [hb, hz]
    · simp only [hb, hz, ↓reduceIte]
      symm; rw [if_neg]; intro h; exact hz (by simpa [Fin.init_snoc] using congrArg Fin.init h)
  · simp only [hb, ↓reduceIte]
    symm; rw [if_neg]; intro h; exact hb (by simpa using congrFun h (Fin.last n))

/-! ### L1: the lifted circuit is `circuitOp C ⊗ I` -/

theorem forall_ne_castSucc {n : ℕ} (s' s : Basis (n + 1)) (q : Fin n) :
    (∀ p, p ≠ q.castSucc → s' p = s p) ↔
      (∀ p, p ≠ q → Fin.init s' p = Fin.init s p) ∧ s' (Fin.last n) = s (Fin.last n) := by
  rw [Fin.forall_fin_succ']
  simp only [ne_eq, Fin.castSucc_inj, Fin.init]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (Fin.castSucc_lt_last q).ne'⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩

theorem forall_ne_castSucc₂ {n : ℕ} (s' s : Basis (n + 1)) (a b : Fin n) :
    (∀ p, p ≠ a.castSucc → p ≠ b.castSucc → s' p = s p) ↔
      (∀ p, p ≠ a → p ≠ b → Fin.init s' p = Fin.init s p) ∧ s' (Fin.last n) = s (Fin.last n) := by
  rw [Fin.forall_fin_succ']
  simp only [ne_eq, Fin.castSucc_inj, Fin.init]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne'⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ _ => h2⟩

/-- A lifted gate is the gate tensored with the identity on the readout qubit. -/
theorem op_liftGate {n : ℕ} (g : Gate n) : (liftGate g).op = liftM g.op := by
  ext s' s
  cases g with
  | one u q =>
    simp only [liftGate, Gate.op, liftM, Matrix.of_apply, forall_ne_castSucc]
    by_cases h2 : s' (Fin.last n) = s (Fin.last n) <;> simp [h2, Fin.init]
    congr 1
  | two u a b h =>
    simp only [liftGate, Gate.op, liftM, Matrix.of_apply, forall_ne_castSucc₂]
    by_cases h2 : s' (Fin.last n) = s (Fin.last n) <;> simp [h2, Fin.init]
    congr 1

/-- Prepending a gate (applied first) multiplies on the right. -/
theorem circuitOp_cons {n : ℕ} (g : Gate n) (C : List (Gate n)) :
    circuitOp (g :: C) = circuitOp C * g.op := by
  rw [← List.singleton_append, circuitOp_append]
  simp [circuitOp]

/-- **L1 (`lift_op`).** `circuitOp (liftC C) = circuitOp C ⊗ I`; entrywise see `liftM_snoc`. -/
theorem circuitOp_liftC {n : ℕ} (C : List (Gate n)) : circuitOp (liftC C) = liftM (circuitOp C) := by
  induction C with
  | nil => simp [liftC, circuitOp, liftM_one]
  | cons g C ih =>
    rw [liftC, List.map_cons, ← liftC, circuitOp_cons, circuitOp_cons, ih, op_liftGate, liftM_mul]

/-! ### L2: the dagger circuit is the conjugate transpose

One-qubit gates and `CNOT, CZ, SWAP, CH` dagger to a single gate whose matrix is the conjugate
transpose (`T.mat = !![1,0;0,ω]`, `Tdg.mat = !![1,0;0,star ω]`, `star I = -I`, `r2` real);
`CS† = CS·CZ` is checked on the diagonal. -/

theorem op_one_conjTranspose {m : ℕ} (u u' : G1) (q : Fin m) (hu : u'.mat = (u.mat)ᴴ) :
    (Gate.op (.one u q))ᴴ = Gate.op (.one u' q) := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, Gate.op, Matrix.of_apply, hu]
  have hc : (∀ p, p ≠ q → s p = s' p) ↔ (∀ p, p ≠ q → s' p = s p) :=
    ⟨fun h p hp => (h p hp).symm, fun h p hp => (h p hp).symm⟩
  by_cases h : ∀ p, p ≠ q → s' p = s p
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, star_zero]

theorem op_two_conjTranspose {m : ℕ} (u u' : G2) (a b : Fin m) (hab : a ≠ b)
    (hu : u'.mat = (u.mat)ᴴ) :
    (Gate.op (.two u a b hab))ᴴ = Gate.op (.two u' a b hab) := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, Gate.op, Matrix.of_apply, hu]
  have hc : (∀ p, p ≠ a → p ≠ b → s p = s' p) ↔ (∀ p, p ≠ a → p ≠ b → s' p = s p) :=
    ⟨fun h p hp hp' => (h p hp hp').symm, fun h p hp hp' => (h p hp hp').symm⟩
  by_cases h : ∀ p, p ≠ a → p ≠ b → s' p = s p
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, star_zero]

theorem bit2_inj {a b c d : Bool} (h : bit2 a b = bit2 c d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bit2, Fin.ext_iff]

theorem op_two_diagonal {m : ℕ} (u : G2) (a b : Fin m) (hab : a ≠ b)
    (hu : ∀ i j, i ≠ j → u.mat i j = 0) :
    Gate.op (.two u a b hab) =
      Matrix.diagonal (fun s => u.mat (bit2 (s a) (s b)) (bit2 (s a) (s b))) := by
  ext s' s
  simp only [Gate.op, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases e : s' = s
  · subst e; simp
  · rw [if_neg e]
    split_ifs with hc
    · apply hu
      intro h2
      obtain ⟨h1, h2⟩ := bit2_inj h2
      apply e; funext p
      by_cases hpa : p = a
      · subst hpa; exact h1
      · by_cases hpb : p = b
        · subst hpb; exact h2
        · exact hc p hpa hpb
    · rfl

theorem mat_CS_diag : ∀ i j, i ≠ j → G2.CS.mat i j = 0 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [G2.mat]
theorem mat_CZ_diag : ∀ i j, i ≠ j → G2.CZ.mat i j = 0 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [G2.mat]

theorem circuitOp_single {m : ℕ} (g : Gate m) : circuitOp [g] = g.op := by simp [circuitOp]

theorem circuitOp_CS_CZ {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    circuitOp [.two .CS a b hab, .two .CZ a b hab] = (Gate.op (.two .CS a b hab))ᴴ := by
  rw [circuitOp_cons, circuitOp_single, op_two_diagonal _ _ _ _ mat_CS_diag,
    op_two_diagonal _ _ _ _ mat_CZ_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; funext s
  simp only [Pi.star_apply]
  cases s a <;> cases s b <;> simp [G2.mat, bit2]

theorem mat_H_herm : G1.H.mat = (G1.H.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, r2, Matrix.conjTranspose_apply]
theorem mat_T_dag : G1.Tdg.mat = (G1.T.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, Matrix.conjTranspose_apply]
theorem mat_Tdg_dag : G1.T.mat = (G1.Tdg.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, Matrix.conjTranspose_apply]
theorem mat_S_dag : G1.Sdg.mat = (G1.S.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, Matrix.conjTranspose_apply]
theorem mat_Sdg_dag : G1.S.mat = (G1.Sdg.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, Matrix.conjTranspose_apply]
theorem mat_X_herm : G1.X.mat = (G1.X.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, Matrix.conjTranspose_apply]
theorem mat_Z_herm : G1.Z.mat = (G1.Z.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G1.mat, Matrix.conjTranspose_apply]
theorem mat_CNOT_herm : G2.CNOT.mat = (G2.CNOT.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G2.mat, Matrix.conjTranspose_apply]
theorem mat_CZ_herm : G2.CZ.mat = (G2.CZ.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G2.mat, Matrix.conjTranspose_apply]
theorem mat_SWAP_herm : G2.SWAP.mat = (G2.SWAP.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G2.mat, Matrix.conjTranspose_apply]
theorem mat_CH_herm : G2.CH.mat = (G2.CH.mat)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G2.mat, r2, Matrix.conjTranspose_apply]

/-- Each gate's dagger list has operator `(g.op)ᴴ`. -/
theorem circuitOp_dagGate {m : ℕ} (g : Gate (m + 1)) : circuitOp (dagGate g) = (g.op)ᴴ := by
  cases g with
  | one u q =>
    cases u <;> simp only [dagGate, circuitOp_single]
    · exact (op_one_conjTranspose _ _ _ mat_H_herm).symm
    · exact (op_one_conjTranspose _ _ _ mat_T_dag).symm
    · exact (op_one_conjTranspose _ _ _ mat_Tdg_dag).symm
    · exact (op_one_conjTranspose _ _ _ mat_S_dag).symm
    · exact (op_one_conjTranspose _ _ _ mat_Sdg_dag).symm
    · exact (op_one_conjTranspose _ _ _ mat_X_herm).symm
    · exact (op_one_conjTranspose _ _ _ mat_Z_herm).symm
  | two u a b h =>
    cases u <;> simp only [dagGate, circuitOp_single]
    · exact (op_two_conjTranspose _ _ _ _ _ mat_CNOT_herm).symm
    · exact (op_two_conjTranspose _ _ _ _ _ mat_CZ_herm).symm
    · exact circuitOp_CS_CZ a b h
    · exact (op_two_conjTranspose _ _ _ _ _ mat_SWAP_herm).symm
    · exact (op_two_conjTranspose _ _ _ _ _ mat_CH_herm).symm

theorem circuitOp_reverse_flatMap_dagGate {m : ℕ} (l : List (Gate (m + 1))) :
    circuitOp (l.reverse.flatMap dagGate) = (circuitOp l)ᴴ := by
  induction l with
  | nil => simp [circuitOp]
  | cons g l ih =>
    rw [List.reverse_cons, List.flatMap_append, circuitOp_append, ih, List.flatMap_singleton,
      circuitOp_dagGate, circuitOp_cons, Matrix.conjTranspose_mul]

/-- **L2 (`dag_op`).** `circuitOp (dagC C) = (circuitOp (liftC C))ᴴ`. -/
theorem circuitOp_dagC {n : ℕ} (C : List (Gate n)) : circuitOp (dagC C) = (circuitOp (liftC C))ᴴ :=
  circuitOp_reverse_flatMap_dagGate _

/-! ### L3: the readout CNOT, and the main theorem -/

theorem CNOT_entry (a c a' b : Bool) :
    G2.CNOT.mat (bit2 a c) (bit2 a' b) = if a = a' ∧ c = xor b a' then 1 else 0 := by
  cases a <;> cases c <;> cases a' <;> cases b <;> simp [G2.mat, bit2]

/-- **L3 (`cnot_readout`).** `⟨w,c| CNOT_{f→r} |z,b⟩ = [w = z ∧ c = b ⊕ z f]`. -/
theorem cnot_readout {n : ℕ} (f : Fin n) (w z : Basis n) (c b : Bool) :
    (ctrlGate f).op (Fin.snoc w c) (Fin.snoc z b) = if w = z ∧ c = xor b (z f) then 1 else 0 := by
  simp only [ctrlGate, Gate.op, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, CNOT_entry]
  have hcond : (∀ p : Fin (n + 1), p ≠ f.castSucc → p ≠ Fin.last n →
      (Fin.snoc w c : Basis (n + 1)) p = (Fin.snoc z b : Basis (n + 1)) p) ↔
      ∀ p : Fin n, p ≠ f → w p = z p := by
    rw [Fin.forall_fin_succ']
    simp only [ne_eq, Fin.castSucc_inj, Fin.snoc_castSucc, Fin.snoc_last, not_true_eq_false,
      false_imp_iff, imp_true_iff, and_true]
    constructor
    · intro h p hp; exact h p hp (Fin.castSucc_lt_last p).ne
    · intro h p hp _; exact h p hp
  by_cases hc : ∀ p : Fin n, p ≠ f → w p = z p
  · rw [if_pos (hcond.2 hc)]
    have hwz : w = z ↔ w f = z f := by
      constructor
      · intro h; rw [h]
      · intro h; funext p; by_cases hp : p = f
        · subst hp; exact h
        · exact hc p hp
    by_cases h1 : w f = z f
    · simp [hwz.2 h1]
    · have : ¬ w = z := fun h => h1 (hwz.1 h)
      simp [h1, this]
  · rw [if_neg (fun h => hc (hcond.1 h))]
    have : ¬ w = z := fun h => hc (fun p _ => by rw [h])
    simp [this]

/-- `(CNOT_{f→r} · (U ⊗ I)) |x,0⟩` has `⟨w,c|`-entry `[c = w f] · ⟨w|U|x⟩`. -/
theorem cnot_mul_liftM {n : ℕ} (f : Fin n) (U : Matrix (Basis n) (Basis n) ℂ) (w x : Basis n)
    (c : Bool) :
    ((ctrlGate f).op * liftM U) (Fin.snoc w c) (Fin.snoc x false) =
      if c = w f then U w x else 0 := by
  rw [Matrix.mul_apply, sum_basis_snoc]
  simp only [cnot_readout, liftM_snoc, Fintype.sum_bool]
  rw [Finset.sum_eq_single w]
  · by_cases h : c = w f <;> simp [h]
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ w) h

/-- **The acceptance probability is one amplitude**: `⟨x,1| C' |x,0⟩ = p_acc(x)` for
`C' = accCircuit C f = C · CNOT_{f→r} · C†`. -/
theorem acceptance_eq_amplitude {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) :
    amplitude (accCircuit C f) (ext0 x) (ext1 x) = (pacc C f x : ℂ) := by
  rw [amplitude, accCircuit, circuitOp_append, circuitOp_append, circuitOp_single, circuitOp_dagC,
    circuitOp_liftC, ext0, ext1, Matrix.mul_apply, sum_basis_snoc, pacc, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [cnot_mul_liftM, Matrix.conjTranspose_apply, liftM_snoc, Fintype.sum_bool, amplitude]
  cases hw : w f <;> simp [Complex.normSq_eq_conj_mul_self]

end EthFollowup.Quantum
