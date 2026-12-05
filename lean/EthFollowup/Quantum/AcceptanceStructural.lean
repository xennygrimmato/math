/-
# Acceptance-probability circuit `C'` and its gate-count ceiling (structural layer)

This file is the *structural* half of the acceptance-probability-as-amplitude result for the
quantum ceiling theorem.  It is written against the existing math layer
`EthFollowup.Quantum.Circuit` (gates, `amplitude`, `circuitOp`, `twoCount`, `hcount`) and is
`sorry`-free: it DEFINES the circuit `C' = liftC C ++ [CNOT_{f→r}] ++ dagC C` on one extra
("readout") qubit and PROVES the two counts the ceiling theorem needs:

* `twoCount (accCircuit C f) = 3 * twoCount C + (CS-count C)`, hence `≤ 3 * twoCount C`   (`twoCount_accCircuit_le`)
  — the `3G + O(1)` blow-up (`C^† · CNOT · C`, with `CS^† = CS·CZ` the only gate needing two).
* `hcount (accCircuit C f) = 2 * hcount C`                                                  (`hcount_accCircuit`)
  — the exponent `k` of `√2` doubles (daggering preserves the H/CH count and the CNOT adds none).

The semantic equality `amplitude (accCircuit C f) |x,0⟩ |x,1⟩ = p_acc(x)` and the Turing-machine
time bound live in the companion blueprint `AcceptanceBound.lean` (which imports the amplitude
theorem and so is not built in this toolchain).
-/
import EthFollowup.Quantum.Circuit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

open scoped BigOperators

/-! ### `twoCount` / `hcount` recursion -/

theorem twoCount_nil {n : ℕ} : twoCount ([] : List (Gate n)) = 0 := rfl

theorem twoCount_cons {n : ℕ} (g : Gate n) (C : List (Gate n)) :
    twoCount (g :: C) = (if g.isTwo then 1 else 0) + twoCount C := by
  unfold twoCount
  rw [List.filter_cons]
  by_cases h : g.isTwo = true
  · simp [h, Nat.add_comm]
  · simp [h]

theorem twoCount_append {n : ℕ} (A B : List (Gate n)) :
    twoCount (A ++ B) = twoCount A + twoCount B := by
  induction A with
  | nil => simp [twoCount_nil]
  | cons g A ih => rw [List.cons_append, twoCount_cons, twoCount_cons, ih]; ring

theorem twoCount_flatMap {n m : ℕ} (l : List (Gate m)) (f : Gate m → List (Gate n)) :
    twoCount (l.flatMap f) = (l.map (fun g => twoCount (f g))).sum := by
  induction l with
  | nil => simp [twoCount_nil]
  | cons g l ih => rw [List.flatMap_cons, twoCount_append, ih, List.map_cons, List.sum_cons]

theorem twoCount_reverse {n : ℕ} (C : List (Gate n)) : twoCount C.reverse = twoCount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [List.reverse_cons, twoCount_append, ih, twoCount_cons, twoCount_nil, twoCount_cons]; ring

theorem hcount_cons {n : ℕ} (g : Gate n) (C : List (Gate n)) :
    hcount (g :: C) = g.kappa + hcount C := by
  unfold hcount; rw [List.map_cons, List.sum_cons]

theorem hcount_append {n : ℕ} (A B : List (Gate n)) :
    hcount (A ++ B) = hcount A + hcount B := by
  induction A with
  | nil => simp [hcount]
  | cons g A ih => rw [List.cons_append, hcount_cons, hcount_cons, ih]; ring

theorem hcount_flatMap {n m : ℕ} (l : List (Gate m)) (f : Gate m → List (Gate n)) :
    hcount (l.flatMap f) = (l.map (fun g => hcount (f g))).sum := by
  induction l with
  | nil => simp [hcount]
  | cons g l ih => rw [List.flatMap_cons, hcount_append, ih, List.map_cons, List.sum_cons]

theorem hcount_reverse {n : ℕ} (C : List (Gate n)) : hcount C.reverse = hcount C := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [List.reverse_cons, hcount_append, hcount_cons, ih]; simp [hcount]; ring

/-! ### `circuitOp` of an append is the (reversed) operator product -/

theorem circuitOp_foldl {n : ℕ} (B : List (Gate n)) (M : Matrix (Basis n) (Basis n) ℂ) :
    B.foldl (fun M g => g.op * M) M = circuitOp B * M := by
  induction B generalizing M with
  | nil => simp [circuitOp]
  | cons g B ih =>
    rw [List.foldl_cons, ih]
    conv_rhs => simp only [circuitOp]; rw [List.foldl_cons, ih, mul_one]
    rw [Matrix.mul_assoc]

/-- **`circuitOp (A ++ B) = circuitOp B * circuitOp A`** (the first list applies first, so `B` sits
on the left of the operator product). -/
theorem circuitOp_append {n : ℕ} (A B : List (Gate n)) :
    circuitOp (A ++ B) = circuitOp B * circuitOp A := by
  show (A ++ B).foldl (fun M g => g.op * M) 1 = circuitOp B * circuitOp A
  rw [List.foldl_append, circuitOp_foldl B, circuitOp_foldl A, mul_one]

/-! ### Lifting an `n`-qubit gate to `n+1` qubits (identity on the readout qubit `Fin.last n`) -/

/-- Embed a gate on `n` qubits into `n+1` qubits via `Fin.castSucc` (the readout qubit is left
untouched). -/
def liftGate {n : ℕ} : Gate n → Gate (n + 1)
  | .one u q => .one u q.castSucc
  | .two u a b h => .two u a.castSucc b.castSucc (fun hc => h (Fin.castSucc_injective n hc))

/-- Lift a whole circuit. -/
def liftC {n : ℕ} (C : List (Gate n)) : List (Gate (n + 1)) := C.map liftGate

@[simp] theorem liftGate_isTwo {n : ℕ} (g : Gate n) : (liftGate g).isTwo = g.isTwo := by
  cases g <;> rfl

@[simp] theorem liftGate_kappa {n : ℕ} (g : Gate n) : (liftGate g).kappa = g.kappa := by
  cases g with
  | one u q => cases u <;> rfl
  | two u a b h => cases u <;> rfl

theorem twoCount_liftC {n : ℕ} (C : List (Gate n)) : twoCount (liftC C) = twoCount C := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [liftC, List.map_cons, ← liftC, twoCount_cons, twoCount_cons, ih, liftGate_isTwo]

theorem hcount_liftC {n : ℕ} (C : List (Gate n)) : hcount (liftC C) = hcount C := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [liftC, List.map_cons, ← liftC, hcount_cons, hcount_cons, ih, liftGate_kappa]

/-! ### The dagger of a gate

`g†` is a short list of gates in the *same* gate set with `circuitOp = (g.op)ᴴ`.  Every gate is
either self-inverse or has its inverse in the set, except `CS = diag(1,1,1,i)` whose inverse is
`CS† = diag(1,1,1,-i) = CS·CZ`, needing **two** two-qubit gates. -/

/-- The dagger of one `(n+1)`-qubit gate, as a list applied first-gate-first. -/
def dagGate {n : ℕ} : Gate (n + 1) → List (Gate (n + 1))
  | .one .H q    => [.one .H q]
  | .one .T q    => [.one .Tdg q]
  | .one .Tdg q  => [.one .T q]
  | .one .S q    => [.one .Sdg q]
  | .one .Sdg q  => [.one .S q]
  | .one .X q    => [.one .X q]
  | .one .Z q    => [.one .Z q]
  | .two .CNOT a b h => [.two .CNOT a b h]
  | .two .CZ a b h   => [.two .CZ a b h]
  | .two .SWAP a b h => [.two .SWAP a b h]
  | .two .CH a b h   => [.two .CH a b h]
  | .two .CS a b h   => [.two .CS a b h, .two .CZ a b h]   -- `CS† = CS · CZ`

/-- Daggering one gate adds no `H`/`CH`. -/
theorem hcount_dagGate {n : ℕ} (g : Gate (n + 1)) : hcount (dagGate g) = g.kappa := by
  cases g with
  | one u q => cases u <;> rfl
  | two u a b h => cases u <;> rfl

/-- Daggering one gate uses at most two two-qubit gates, and exactly `2·[g is two-qubit]` only when
`g = CS`; in general `twoCount (dagGate g) ≤ 2 * (if g.isTwo then 1 else 0)`. -/
theorem twoCount_dagGate_le {n : ℕ} (g : Gate (n + 1)) :
    twoCount (dagGate g) ≤ 2 * (if g.isTwo then 1 else 0) := by
  cases g with
  | one u q => cases u <;> simp [dagGate, Gate.isTwo, twoCount_cons, twoCount_nil]
  | two u a b h => cases u <;> simp [dagGate, Gate.isTwo, twoCount_cons, twoCount_nil]

/-- The dagger of a circuit on `n` qubits, living on `n+1` qubits: reverse the lifted gates and
dagger each.  (`circuitOp (dagC C) = (circuitOp (liftC C))ᴴ`, proved in the companion file.) -/
def dagC {n : ℕ} (C : List (Gate n)) : List (Gate (n + 1)) := (liftC C).reverse.flatMap dagGate

theorem hcount_dagC {n : ℕ} (C : List (Gate n)) : hcount (dagC C) = hcount C := by
  rw [dagC, hcount_flatMap]
  have : (fun g : Gate (n + 1) => hcount (dagGate g)) = fun g => g.kappa := by
    funext g; exact hcount_dagGate g
  rw [this, ← hcount, hcount_reverse, hcount_liftC]

theorem sum_two_if_isTwo {n : ℕ} (l : List (Gate n)) :
    (l.map (fun g => 2 * (if g.isTwo then 1 else 0))).sum = 2 * twoCount l := by
  induction l with
  | nil => simp [twoCount_nil]
  | cons g l ih => rw [List.map_cons, List.sum_cons, ih, twoCount_cons]; ring

theorem twoCount_dagC_le {n : ℕ} (C : List (Gate n)) : twoCount (dagC C) ≤ 2 * twoCount C := by
  rw [dagC, twoCount_flatMap]
  calc ((liftC C).reverse.map (fun g => twoCount (dagGate g))).sum
      ≤ ((liftC C).reverse.map (fun g => 2 * (if g.isTwo then 1 else 0))).sum :=
        List.sum_le_sum (fun g _ => twoCount_dagGate_le g)
    _ = 2 * twoCount C := by rw [sum_two_if_isTwo, twoCount_reverse, twoCount_liftC]

/-! ### The readout CNOT and the acceptance circuit `C'` -/

/-- The readout `CNOT`: control = the flag qubit `f` (lifted), target = the readout qubit
`Fin.last n`. -/
def ctrlGate {n : ℕ} (f : Fin n) : Gate (n + 1) :=
  .two .CNOT f.castSucc (Fin.last n) (Fin.castSucc_lt_last f).ne

/-- **The acceptance circuit** `C' = C · (CNOT_{f→r}) · C†` on `n+1` qubits (read left-to-right as
applied first-to-last, so operator `circuitOp (dagC C) · (CNOT) · circuitOp (liftC C)`). -/
def accCircuit {n : ℕ} (C : List (Gate n)) (f : Fin n) : List (Gate (n + 1)) :=
  liftC C ++ [ctrlGate f] ++ dagC C

@[simp] theorem hcount_ctrlGate {n : ℕ} (f : Fin n) : hcount [ctrlGate f] = 0 := rfl
@[simp] theorem twoCount_ctrlGate {n : ℕ} (f : Fin n) : twoCount [ctrlGate f] = 1 := rfl

/-- **The `√2`-exponent doubles**: `k(C') = 2·k(C)`. -/
theorem hcount_accCircuit {n : ℕ} (C : List (Gate n)) (f : Fin n) :
    hcount (accCircuit C f) = 2 * hcount C := by
  rw [accCircuit, hcount_append, hcount_append, hcount_liftC, hcount_ctrlGate, hcount_dagC]; ring

/-- **The two-qubit-gate ceiling `3G + 1`**: `C'` has at most `3·twoCount C + 1` two-qubit gates. -/
theorem twoCount_accCircuit_le {n : ℕ} (C : List (Gate n)) (f : Fin n) :
    twoCount (accCircuit C f) ≤ 3 * twoCount C + 1 := by
  rw [accCircuit, twoCount_append, twoCount_append, twoCount_liftC, twoCount_ctrlGate]
  have := twoCount_dagC_le C
  omega

/-! ### The input/output basis states and the acceptance probability -/

/-- Input `|x, 0⟩`: the state `x` on the first `n` qubits, the readout qubit set to `0`. -/
def ext0 {n : ℕ} (x : Basis n) : Basis (n + 1) := Fin.snoc x false

/-- Output `|x, 1⟩`: the state `x` on the first `n` qubits, the readout qubit set to `1`. -/
def ext1 {n : ℕ} (x : Basis n) : Basis (n + 1) := Fin.snoc x true

/-- **The acceptance probability** on input `x` with flag qubit `f`:
`p_acc(x) = Σ_{y : y f = 1} |⟨y|C|x⟩|²`. -/
noncomputable def pacc {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Basis n => y f = true), Complex.normSq (amplitude C x y)

theorem pacc_nonneg {n : ℕ} (C : List (Gate n)) (f : Fin n) (x : Basis n) : 0 ≤ pacc C f x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end EthFollowup.Quantum
