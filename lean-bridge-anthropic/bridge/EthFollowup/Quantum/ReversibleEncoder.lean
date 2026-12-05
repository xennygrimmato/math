/-
# A verified compiler from classical Boolean circuits to reversible gate circuits (Bennett style)

`research/quantum-lb/notes.md` §2 ("apply the reversible encoder Ê_x … O(n) two-qubit gates") and
§8 item 1.  Written against `Circuit` (gate set, `circuitOp`, `twoCount`, `hcount`),
`AcceptanceStructural` (`circuitOp_append`, `twoCount_append`, `hcount_append`), `EPRSum`
(`rightPart`), `Detector` (`det_EncSpec`, `det_in3`) and `DetectorCircuit` (`dc_EncSpec`).  `sorry`-free, no new axioms; every name
carries the prefix `rev_`.

## Basis actions
* `rev_Mono C f φ` : `⟨y|C|x⟩ = [y = f x]·φ(x)` (a monomial matrix), `rev_Perm C f` : the same with
  `φ = 1` (a basis permutation).  Composition: `rev_Mono_append`, `rev_Perm_append`, `rev_Perm_list`
  (a list of gates each acting as a basis permutation acts as the composite, first gate first).
* `rev_mono_X`, `rev_mono_cnot` (`G2.mat .CNOT` is indexed `2·b₁ + b₂`, first qubit = control; checked
  entry by entry), `rev_mono_T`, `rev_mono_Tdg` (phases `ω^{x_q}`, `ω^{7x_q}`), `rev_H_op`.
* **Toffoli** `rev_toffoliD a b c = H_c · [6 CNOT + 7 T/T†] · H_c` (the standard 7-T decomposition,
  with the trailing `CNOT_ab T_a T†_b CNOT_ab` moved before the last `H_c`, which it commutes with):
  the core is `CCZ` (`rev_toffCore_mono`, phase `ω^{4abc}`), and
  `rev_toffoliD_op : ⟨y|Tof|x⟩ = [y = x[c := x_c ⊕ x_a x_b]]`.  Counts: 6 two-qubit gates, `hcount = 2`,
  15 gates.  `rev_toffoli` / `rev_cnot` are the guarded versions (empty on coinciding qubits).

## Classical circuits and the compiler
* `rev_BGate m` : `and i j | xor i j | not i | const b | copy i` on wires `Fin m` (fan-in ≤ 2;
  `{AND, NOT}` is already functionally complete, so every fan-in-2 Boolean gate is a constant number
  of these).  `rev_BCirc k s` : a straight-line circuit, `k` inputs, `s` gates, gate `t` reading wires
  `< k + t` and defining wire `k + t`.  `rev_eval c x : Fin (k + s) → Bool` : all wire values.
* `rev_compile c outs : List (Gate (k + s + o))`, register `|inputs (k) | wires (s) | outputs (o)⟩`;
  `outs : Fin o → Option (Fin (k + s))` (output `r` copies wire `outs r`, or stays `0` on `none`).
  Gate by gate (XOR into a fresh qubit): AND → Toffoli (CNOT if both inputs are the same wire),
  XOR → 2 CNOT, NOT → X + CNOT, const → X or nothing, copy → CNOT; then one CNOT per output.
* `rev_compile_spec` : on `|x, 0^s, 0^o⟩` the output is exactly `|eval c x, outputs⟩` (garbage = all
  gate-wire values).  `rev_compile_twoCount : twoCount ≤ 6s + o`, `rev_compile_hcount : hcount ≤ 2s`.
* `rev_det_EncSpec` : with the detector layout `u + g + 3(v + w)` and `rev_detOuts w pos`, the compiled
  circuit satisfies `det_EncSpec` exactly (no relabelling needed), garbage `gar j = rightPart (eval c j)`,
  given only `rev_eval c j (pos t i) = var j t i`.  `rev_det_counts` : `≤ 6g + 3(v+w)` two-qubit gates,
  `≤ 2g` Hadamards.  (The classical circuit computing `j ↦ var j` itself is an input of the theorem.)
* `rev_dc_EncSpec` : the same for `DetectorCircuit.dc_EncSpec` (register `u + g + 3(v + w) + 3`, the
  last three qubits the sign bits `sgn j t`, copied from wires `spos t`): the encoder
  `rev_dcEnc w c pos spos` (= `rev_compile` on `u + g + (K + 3)`, definitionally the same register;
  no qubit relabelling), garbage `gar j = rightPart (rev_eval c j)`, hypotheses
  `rev_eval c j (pos t i) = var j t i` and `rev_eval c j (spos t) = sgn j t`.
  `rev_dc_counts` : `≤ 6g + 3(v + w) + 3` two-qubit gates, `≤ 2g` Hadamards.
-/
import EthFollowup.Quantum.DetectorCircuit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

open scoped BigOperators Matrix
open Finset

section Mono

variable {n : ℕ}

/-- `C` acts as a monomial matrix: `⟨y|C|x⟩ = [y = f x] · φ x`. -/
def rev_Mono (C : List (Gate n)) (f : Basis n → Basis n) (φ : Basis n → ℂ) : Prop :=
  ∀ x y, circuitOp C y x = if y = f x then φ x else 0

/-- `C` acts as the basis map `f`: `⟨y|C|x⟩ = [y = f x]`. -/
def rev_Perm (C : List (Gate n)) (f : Basis n → Basis n) : Prop :=
  ∀ x y, circuitOp C y x = if y = f x then 1 else 0

theorem rev_Perm_iff (C : List (Gate n)) (f : Basis n → Basis n) :
    rev_Perm C f ↔ rev_Mono C f (fun _ => 1) := Iff.rfl

theorem rev_Mono_congr {C : List (Gate n)} {f f' : Basis n → Basis n} {φ φ' : Basis n → ℂ}
    (h : rev_Mono C f φ) (hf : ∀ x, f x = f' x) (hφ : ∀ x, φ x = φ' x) : rev_Mono C f' φ' := by
  intro x y; rw [h, hf, hφ]

theorem rev_Mono_append {A B : List (Gate n)} {f g : Basis n → Basis n} {φ ψ : Basis n → ℂ}
    (hA : rev_Mono A f φ) (hB : rev_Mono B g ψ) :
    rev_Mono (A ++ B) (fun x => g (f x)) (fun x => φ x * ψ (f x)) := by
  intro x y
  rw [circuitOp_append, Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · rw [hA, hB, if_pos rfl]; split_ifs <;> ring
  · intro z _ hz; rw [hA, if_neg hz, mul_zero]
  · simp

theorem rev_Mono_cons {g : Gate n} {C : List (Gate n)} {f h : Basis n → Basis n} {φ ψ : Basis n → ℂ}
    (hg : rev_Mono [g] f φ) (hC : rev_Mono C h ψ) :
    rev_Mono (g :: C) (fun x => h (f x)) (fun x => φ x * ψ (f x)) :=
  rev_Mono_append (A := [g]) hg hC

theorem rev_Mono_nil : rev_Mono ([] : List (Gate n)) id (fun _ => 1) := by
  intro x y; simp [circuitOp, Matrix.one_apply, eq_comm]

theorem rev_Perm_nil : rev_Perm ([] : List (Gate n)) id := rev_Mono_nil

/-- **Composition of permutation actions.** -/
theorem rev_Perm_append {A B : List (Gate n)} {f g : Basis n → Basis n}
    (hA : rev_Perm A f) (hB : rev_Perm B g) : rev_Perm (A ++ B) (fun x => g (f x)) :=
  rev_Mono_congr (rev_Mono_append hA hB) (fun _ => rfl) (fun _ => mul_one 1)

theorem rev_Perm_congr {C : List (Gate n)} {f f' : Basis n → Basis n}
    (h : rev_Perm C f) (hf : ∀ x, f x = f' x) : rev_Perm C f' :=
  rev_Mono_congr h hf (fun _ => rfl)

/-- **A list of gates, each acting as a basis permutation, acts as the composite permutation**
(first gate first). -/
theorem rev_Perm_list (L : List (Gate n)) (σ : Gate n → Basis n → Basis n)
    (h : ∀ g ∈ L, rev_Perm [g] (σ g)) :
    rev_Perm L (fun x => L.foldl (fun z g => σ g z) x) := by
  induction L with
  | nil => exact rev_Perm_congr rev_Perm_nil (fun _ => rfl)
  | cons g L ih =>
    have := rev_Perm_append (A := [g]) (h g (List.mem_cons_self ..))
      (ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    exact rev_Perm_congr this (fun _ => rfl)

theorem rev_circuitOp_single (g : Gate n) : circuitOp [g] = g.op := by simp [circuitOp]

/-- One-qubit gate with a monomial matrix. -/
theorem rev_mono_one (u : G1) (q : Fin n) (σ : Bool → Bool) (c : Bool → ℂ)
    (h : ∀ b b', u.mat (bit b') (bit b) = if b' = σ b then c b else 0) :
    rev_Mono [Gate.one u q] (fun x => Function.update x q (σ (x q))) (fun x => c (x q)) := by
  intro x y
  rw [rev_circuitOp_single]
  simp only [Gate.op, Matrix.of_apply, h, Function.eq_update_iff]
  by_cases hy : ∀ p, p ≠ q → y p = x p
  · rw [if_pos hy]; by_cases h2 : y q = σ (x q)
    · rw [if_pos h2, if_pos ⟨h2, hy⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.1)]
  · rw [if_neg hy, if_neg (fun h => hy h.2)]

theorem rev_bit2_eq {a b c d : Bool} : bit2 a b = bit2 c d ↔ a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem rev_mono_cnot (a b : Fin n) (h : a ≠ b) :
    rev_Mono [Gate.two .CNOT a b h] (fun x => Function.update x b (xor (x b) (x a))) (fun _ => 1) := by
  intro x y
  rw [rev_circuitOp_single]
  simp only [Gate.op, Matrix.of_apply, Function.eq_update_iff]
  have hm : ∀ a' b' a0 b0 : Bool, G2.mat .CNOT (bit2 a' b') (bit2 a0 b0) =
      if a' = a0 ∧ b' = xor b0 a0 then 1 else 0 := by
    intro a' b' a0 b0
    cases a' <;> cases b' <;> cases a0 <;> cases b0 <;> rfl
  rw [hm]
  by_cases hy : ∀ p, p ≠ a → p ≠ b → y p = x p
  · rw [if_pos hy]
    by_cases h2 : y a = x a ∧ y b = xor (x b) (x a)
    · rw [if_pos h2, if_pos ⟨h2.2, fun p hp => if_pos_helper hy h2 p hp⟩]
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩; exact h2 ⟨h4 a h, h3⟩
  · rw [if_neg hy, if_neg]
    rintro ⟨h3, h4⟩; exact hy fun p hp _ => h4 p (by assumption)
where
  if_pos_helper {y x : Basis n} (hy : ∀ p, p ≠ a → p ≠ b → y p = x p)
      (h2 : y a = x a ∧ y b = xor (x b) (x a)) (p : Fin n) (hp : p ≠ b) : y p = x p := by
    by_cases hpa : p = a
    · subst hpa; exact h2.1
    · exact hy p hpa hp


theorem rev_mono_X (q : Fin n) :
    rev_Mono [Gate.one .X q] (fun x => Function.update x q (!x q)) (fun _ => 1) := by
  refine rev_mono_one .X q (fun b => !b) (fun _ => 1) ?_
  intro b b'; cases b <;> cases b' <;> rfl

theorem rev_ω_seven : star ω = ω ^ 7 := by
  rw [star_ω, show ω ^ 7 = ω ^ 4 * ω ^ 3 by ring, ω_four]; ring

theorem rev_ω_pow_mod (k : ℕ) : ω ^ k = ω ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul]
  rw [show ω ^ 8 = (ω ^ 4) ^ 2 by ring, ω_four]; norm_num

theorem rev_mono_T (q : Fin n) :
    rev_Mono [Gate.one .T q] id (fun x => ω ^ (x q).toNat) := by
  refine rev_Mono_congr (rev_mono_one .T q id (fun b => ω ^ b.toNat) ?_) (fun x => ?_) (fun _ => rfl)
  · intro b b'; cases b <;> cases b' <;> simp [G1.mat, bit]
  · simp

theorem rev_mono_Tdg (q : Fin n) :
    rev_Mono [Gate.one .Tdg q] id (fun x => ω ^ (7 * (x q).toNat)) := by
  refine rev_Mono_congr (rev_mono_one .Tdg q id (fun b => ω ^ (7 * b.toNat)) ?_) (fun x => ?_) (fun _ => rfl)
  · intro b b'; cases b <;> cases b' <;> simp [G1.mat, bit, rev_ω_seven]
  · simp

/-- The Hadamard gate on qubit `q`. -/
theorem rev_H_op (q : Fin n) (x y : Basis n) :
    circuitOp [Gate.one .H q] y x =
      if ∀ p, p ≠ q → y p = x p then (if y q && x q then -r2 else r2) else 0 := by
  rw [rev_circuitOp_single]
  simp only [Gate.op, Matrix.of_apply]
  split_ifs <;> first | rfl | (cases hy : y q <;> cases hx : x q <;> simp_all [G1.mat, bit])

/-- The diagonal core of the Toffoli decomposition (between the two Hadamards on the target):
6 CNOTs and 7 T/T† gates; it acts as `CCZ` = `diag((-1)^{abc})`. -/
def rev_toffCore (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : List (Gate n) :=
  [.two .CNOT b c hbc, .one .Tdg c, .two .CNOT a c hac, .one .T c, .two .CNOT b c hbc, .one .Tdg c,
   .two .CNOT a c hac, .one .T b, .one .T c, .two .CNOT a b hab, .one .T a, .one .Tdg b,
   .two .CNOT a b hab]

theorem rev_toffCore_mono (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rev_Mono (rev_toffCore a b c hab hac hbc) id
      (fun x => if x a && x b && x c then -1 else 1) := by
  have h := rev_Mono_cons (rev_mono_cnot b c hbc) <| rev_Mono_cons (rev_mono_Tdg c) <|
    rev_Mono_cons (rev_mono_cnot a c hac) <| rev_Mono_cons (rev_mono_T c) <|
    rev_Mono_cons (rev_mono_cnot b c hbc) <| rev_Mono_cons (rev_mono_Tdg c) <|
    rev_Mono_cons (rev_mono_cnot a c hac) <| rev_Mono_cons (rev_mono_T b) <|
    rev_Mono_cons (rev_mono_T c) <| rev_Mono_cons (rev_mono_cnot a b hab) <|
    rev_Mono_cons (rev_mono_T a) <| rev_Mono_cons (rev_mono_Tdg b) <| (rev_mono_cnot a b hab)
  refine rev_Mono_congr h (fun x => ?_) (fun x => ?_)
  · funext p
    by_cases hpa : p = a
    · subst hpa; simp [Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    by_cases hpb : p = b
    · subst hpb; simp [Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    by_cases hpc : p = c
    · subst hpc; simp [Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      cases x a <;> cases x b <;> cases x p <;> rfl
    simp [Function.update_apply, hpa, hpb, hpc]
  · simp only [id, Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, if_true,
      if_false, ite_true, ite_false]
    cases x a <;> cases x b <;> cases x c <;> simp only [← pow_add, one_mul, mul_one] <;>
      norm_num <;> rw [rev_ω_pow_mod] <;> norm_num [ω_four]

/-- The exact Toffoli decomposition `H_c · CCZ-core · H_c` (2 H, 7 T/T†, 6 CNOT). -/
def rev_toffoliD (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : List (Gate n) :=
  [Gate.one .H c] ++ rev_toffCore a b c hab hac hbc ++ [Gate.one .H c]

theorem rev_r2_sq : r2 * r2 = 1 / 2 := by
  have h := r2_mul_sqrt2
  have h2 := sqrt2_sq
  linear_combination (-(r2 ^ 2) / 2) * h2 + (1 / 2) * (r2 * ((Real.sqrt 2 : ℝ) : ℂ) + 1) * h

theorem rev_agree_update (y x : Basis n) (c : Fin n) (β : Bool) :
    (∀ p, p ≠ c → y p = Function.update x c β p) ↔ (∀ p, p ≠ c → y p = x p) := by
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  rw [Function.update_of_ne hp]

/-- **Toffoli, exact basis action.** -/
theorem rev_toffoliD_op (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Basis n) :
    circuitOp (rev_toffoliD a b c hab hac hbc) y x =
      if y = Function.update x c (xor (x c) (x a && x b)) then 1 else 0 := by
  have hcore := rev_toffCore_mono a b c hab hac hbc
  have inner : ∀ w, (circuitOp (rev_toffCore a b c hab hac hbc) * circuitOp [Gate.one .H c]) w x =
      (if w a && w b && w c then -1 else 1) * circuitOp [Gate.one .H c] w x := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · rw [hcore]; simp only [id, if_true]
    · intro z _ hz; rw [hcore, if_neg (fun h => hz.symm (by simpa using h)), zero_mul]
    · simp
  rw [rev_toffoliD, circuitOp_append, circuitOp_append, Matrix.mul_apply]
  simp only [inner]
  have hne : Function.update x c false ≠ Function.update x c true := fun h => by
    simpa using congrFun h c
  rw [Fintype.sum_eq_add _ _ hne]
  swap
  · intro w ⟨h1, h2⟩
    have : circuitOp [Gate.one .H c] w x = 0 := by
      rw [rev_H_op c x w, if_neg]
      intro hw
      cases hwc : w c
      · exact h1 ((Function.eq_update_iff).2 ⟨hwc, hw⟩)
      · exact h2 ((Function.eq_update_iff).2 ⟨hwc, hw⟩)
    simp only [inner, this, mul_zero]
  have hHx : ∀ β, circuitOp [Gate.one .H c] (Function.update x c β) x = if β && x c then -r2 else r2 := by
    intro β; rw [rev_H_op, if_pos (fun p hp => Function.update_of_ne hp _ _), Function.update_self]
  have hHy : ∀ β, circuitOp [Gate.one .H c] y (Function.update x c β) =
      if (∀ p, p ≠ c → y p = x p) then (if y c && β then -r2 else r2) else 0 := by
    intro β; rw [rev_H_op, Function.update_self]; simp only [rev_agree_update]
  rw [hHx, hHx, hHy, hHy]
  simp only [Function.update_self, Function.update_of_ne hac, Function.update_of_ne hbc,
    Function.eq_update_iff]
  have hr := rev_r2_sq
  by_cases hA : ∀ p, p ≠ c → y p = x p
  · simp only [eq_true hA, if_true, and_true]
    cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;> cases hyc : y c <;>
      simp <;> linear_combination (2 : ℂ) * hr
  · simp only [eq_false hA, if_false, and_false]; ring

/-- Toffoli on `a, b → c` (empty if the three qubits are not distinct). -/
def rev_toffoli (a b c : Fin n) : List (Gate n) :=
  if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then rev_toffoliD a b c h.1 h.2.1 h.2.2 else []

/-- **Toffoli, exact basis action**: `|x⟩ ↦ |x[c := x_c ⊕ (x_a ∧ x_b)]⟩`. -/
theorem rev_toffoli_op (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : Basis n) :
    circuitOp (rev_toffoli a b c) y x =
      if y = Function.update x c (xor (x c) (x a && x b)) then 1 else 0 := by
  rw [rev_toffoli, dif_pos ⟨hab, hac, hbc⟩, rev_toffoliD_op]

theorem rev_toffoli_perm (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rev_Perm (rev_toffoli a b c) (fun x => Function.update x c (xor (x c) (x a && x b))) :=
  fun x y => rev_toffoli_op a b c hab hac hbc x y

theorem rev_toffoli_twoCount (a b c : Fin n) : twoCount (rev_toffoli a b c) ≤ 6 := by
  unfold rev_toffoli; split_ifs
  · rfl
  · exact Nat.zero_le _


theorem rev_toffoliD_twoCount (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    twoCount (rev_toffoliD a b c hab hac hbc) = 6 := rfl

theorem rev_toffoliD_hcount (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hcount (rev_toffoliD a b c hab hac hbc) = 2 := by
  simp [rev_toffoliD, rev_toffCore, hcount, Gate.kappa]

theorem rev_toffoliD_length (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (rev_toffoliD a b c hab hac hbc).length = 15 := rfl

theorem rev_toffoli_hcount (a b c : Fin n) : hcount (rev_toffoli a b c) ≤ 2 := by
  unfold rev_toffoli; split_ifs
  · rw [rev_toffoliD_hcount]
  · exact Nat.zero_le _

/-- CNOT `a → b` (empty if `a = b`). -/
def rev_cnot (a b : Fin n) : List (Gate n) := if h : a ≠ b then [Gate.two .CNOT a b h] else []

theorem rev_cnot_perm (a b : Fin n) (h : a ≠ b) :
    rev_Perm (rev_cnot a b) (fun x => Function.update x b (xor (x b) (x a))) := by
  rw [rev_cnot, dif_pos h]; exact rev_mono_cnot a b h

theorem rev_X_perm (q : Fin n) : rev_Perm [Gate.one .X q] (fun x => Function.update x q (!x q)) :=
  rev_mono_X q

theorem rev_cnot_twoCount (a b : Fin n) : twoCount (rev_cnot a b) ≤ 1 := by
  unfold rev_cnot; split_ifs
  · rfl
  · exact Nat.zero_le _

theorem rev_cnot_hcount (a b : Fin n) : hcount (rev_cnot a b) = 0 := by
  unfold rev_cnot; split_ifs <;> rfl

end Mono

/-! ## Classical straight-line circuits -/

/-- A classical gate reading wires `Fin m` (fan-in ≤ 2). -/
inductive rev_BGate (m : ℕ)
  | and (i j : Fin m)
  | xor (i j : Fin m)
  | not (i : Fin m)
  | const (b : Bool)
  | copy (i : Fin m)

/-- The value a gate computes from the wire values `w`. -/
def rev_BGate.apply {m : ℕ} : rev_BGate m → (Fin m → Bool) → Bool
  | .and i j, w => w i && w j
  | .xor i j, w => Bool.xor (w i) (w j)
  | .not i, w => !w i
  | .const b, _ => b
  | .copy i, w => w i

/-- A straight-line circuit on `k` input bits with `s` gates; the `t`-th gate reads wires `< k + t`
and defines wire `k + t`. -/
inductive rev_BCirc (k : ℕ) : ℕ → Type
  | nil : rev_BCirc k 0
  | snoc {s : ℕ} (c : rev_BCirc k s) (g : rev_BGate (k + s)) : rev_BCirc k (s + 1)

/-- All wire values (inputs first). -/
def rev_eval {k : ℕ} : {s : ℕ} → rev_BCirc k s → (Fin k → Bool) → (Fin (k + s) → Bool)
  | _, .nil, x => x
  | _, @rev_BCirc.snoc _ s c g, x => Fin.snoc (α := fun _ => Bool) (rev_eval c x) (g.apply (rev_eval c x))

theorem rev_eval_snoc {k s : ℕ} (c : rev_BCirc k s) (g : rev_BGate (k + s)) (x : Fin k → Bool)
    (w : Fin (k + (s + 1))) :
    rev_eval (.snoc c g) x w =
      if h : w.val < k + s then rev_eval c x ⟨w.val, h⟩ else g.apply (rev_eval c x) := by
  show Fin.snoc (α := fun _ => Bool) (rev_eval c x) (g.apply (rev_eval c x)) (w : Fin (k + s + 1)) = _
  simp only [Fin.snoc, Nat.add_eq]
  split_ifs <;> rfl

theorem rev_eval_input {k : ℕ} : ∀ {s : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool) (w : Fin (k + s))
    (h : w.val < k), rev_eval c x w = x ⟨w.val, h⟩
  | _, .nil, x, w, h => rfl
  | _, @rev_BCirc.snoc _ s c g, x, w, h => by
    rw [rev_eval_snoc, dif_pos (by omega), rev_eval_input c x _ h]

/-! ## The compiler -/

section Compile

variable {N : ℕ}

/-- One classical gate, writing (XOR-ing) its value into qubit `t`; the wires live at `e`. -/
def rev_gateC {m : ℕ} (e : Fin m → Fin N) (t : Fin N) : rev_BGate m → List (Gate N)
  | .and i j => if i = j then rev_cnot (e i) t else rev_toffoli (e i) (e j) t
  | .xor i j => rev_cnot (e i) t ++ rev_cnot (e j) t
  | .not i => [Gate.one .X t] ++ rev_cnot (e i) t
  | .const b => if b then [Gate.one .X t] else []
  | .copy i => rev_cnot (e i) t

theorem rev_gateC_perm {m : ℕ} (e : Fin m → Fin N) (t : Fin N) (he : Function.Injective e)
    (ht : ∀ w, e w ≠ t) (g : rev_BGate m) :
    rev_Perm (rev_gateC e t g)
      (fun z => Function.update z t (xor (z t) (g.apply (fun w => z (e w))))) := by
  cases g with
  | and i j =>
    simp only [rev_gateC, rev_BGate.apply]
    split_ifs with hij
    · subst hij
      exact rev_Perm_congr (rev_cnot_perm _ _ (ht i)) (fun z => by rw [Bool.and_self])
    · exact rev_toffoli_perm _ _ _ (he.ne hij) (ht i) (ht j)
  | xor i j =>
    refine rev_Perm_congr (rev_Perm_append (rev_cnot_perm _ _ (ht i)) (rev_cnot_perm _ _ (ht j)))
      (fun z => ?_)
    simp only [rev_BGate.apply, Function.update_idem, Function.update_self,
      Function.update_of_ne (ht j), Bool.xor_assoc]
  | not i =>
    refine rev_Perm_congr (rev_Perm_append (rev_X_perm t) (rev_cnot_perm _ _ (ht i)))
      (fun z => ?_)
    simp only [rev_BGate.apply, Function.update_idem, Function.update_self,
      Function.update_of_ne (ht i)]
    congr 1; cases z t <;> cases z (e i) <;> rfl
  | const b =>
    cases b
    · exact rev_Perm_congr rev_Perm_nil (fun z => by simp [rev_BGate.apply])
    · exact rev_Perm_congr (rev_X_perm t) (fun z => by simp [rev_BGate.apply])
  | copy i => exact rev_cnot_perm _ _ (ht i)

theorem rev_gateC_twoCount {m : ℕ} (e : Fin m → Fin N) (t : Fin N) (g : rev_BGate m) :
    twoCount (rev_gateC e t g) ≤ 6 := by
  cases g with
  | and i j =>
    simp only [rev_gateC]; split_ifs
    · exact (rev_cnot_twoCount _ _).trans (by norm_num)
    · exact rev_toffoli_twoCount _ _ _
  | xor i j =>
    simp only [rev_gateC]; rw [twoCount_append]
    have := rev_cnot_twoCount (e i) t; have := rev_cnot_twoCount (e j) t; omega
  | not i =>
    simp only [rev_gateC]; rw [twoCount_append]
    have := rev_cnot_twoCount (e i) t
    have h0 : twoCount [Gate.one .X t] = 0 := rfl
    omega
  | const b => cases b <;> simp [rev_gateC, twoCount, Gate.isTwo]
  | copy i => exact (rev_cnot_twoCount _ _).trans (by norm_num)

theorem rev_gateC_hcount {m : ℕ} (e : Fin m → Fin N) (t : Fin N) (g : rev_BGate m) :
    hcount (rev_gateC e t g) ≤ 2 := by
  cases g with
  | and i j =>
    simp only [rev_gateC]; split_ifs
    · rw [rev_cnot_hcount]; norm_num
    · exact rev_toffoli_hcount _ _ _
  | xor i j => simp only [rev_gateC]; rw [hcount_append, rev_cnot_hcount, rev_cnot_hcount]; norm_num
  | not i =>
    simp only [rev_gateC]; rw [hcount_append, rev_cnot_hcount]
    simp [hcount, Gate.kappa]
  | const b => cases b <;> simp [rev_gateC, hcount, Gate.kappa]
  | copy i => rw [rev_gateC, rev_cnot_hcount]; norm_num

/-- The compiled gate list of a classical circuit whose wires live at qubits `e`. -/
def rev_gates {k : ℕ} : {s : ℕ} → rev_BCirc k s → (Fin (k + s) → Fin N) → List (Gate N)
  | _, .nil, _ => []
  | _, @rev_BCirc.snoc _ s c g, e =>
      rev_gates c (fun w => e (Fin.castSucc (n := k + s) w)) ++
        rev_gateC (fun w => e (Fin.castSucc (n := k + s) w)) (e (Fin.last (k + s))) g

/-- The basis permutation of `rev_gates`. -/
def rev_F {k : ℕ} : {s : ℕ} → rev_BCirc k s → (Fin (k + s) → Fin N) → Basis N → Basis N
  | _, .nil, _ => id
  | _, @rev_BCirc.snoc _ s c g, e => fun z =>
      Function.update (rev_F c (fun w => e (Fin.castSucc (n := k + s) w)) z) (e (Fin.last (k + s)))
        (xor (rev_F c (fun w => e (Fin.castSucc (n := k + s) w)) z (e (Fin.last (k + s))))
          (g.apply (fun w => rev_F c (fun w => e (Fin.castSucc (n := k + s) w)) z (e (Fin.castSucc (n := k + s) w)))))

theorem rev_gates_perm {k : ℕ} : ∀ {s : ℕ} (c : rev_BCirc k s) (e : Fin (k + s) → Fin N),
    Function.Injective e → rev_Perm (rev_gates c e) (rev_F c e)
  | _, .nil, e, he => rev_Perm_nil
  | _, @rev_BCirc.snoc _ s c g, e, he => by
    have he' : Function.Injective (fun w => e (Fin.castSucc (n := k + s) w)) :=
      he.comp (Fin.castSucc_injective _)
    exact rev_Perm_congr (rev_Perm_append (rev_gates_perm c _ he')
      (rev_gateC_perm _ _ he' (fun w h => (Fin.castSucc_lt_last w).ne (he h)) g)) (fun _ => rfl)

theorem rev_F_spec {k : ℕ} (x : Fin k → Bool) : ∀ {s : ℕ} (c : rev_BCirc k s) (e : Fin (k + s) → Fin N),
    Function.Injective e → ∀ z : Basis N,
    (∀ w : Fin (k + s), z (e w) = if h : w.val < k then x ⟨w.val, h⟩ else false) →
    (∀ w, rev_F c e z (e w) = rev_eval c x w) ∧ (∀ p, (∀ w, e w ≠ p) → rev_F c e z p = z p)
  | _, .nil, e, he, z, hz => by
    refine ⟨fun w => ?_, fun p _ => rfl⟩
    show z (e w) = _
    rw [hz]; exact dif_pos (show (w : ℕ) < k from w.isLt)
  | _, @rev_BCirc.snoc _ s c g, e, he, z, hz => by
    have he' : Function.Injective (fun w => e (Fin.castSucc (n := k + s) w)) :=
      he.comp (Fin.castSucc_injective _)
    obtain ⟨ih1, ih2⟩ := rev_F_spec x c _ he' z (fun w => hz _)
    have hlast : ∀ w : Fin (k + s), e (Fin.castSucc (n := k + s) w) ≠ e (Fin.last (k + s)) := fun w h => (Fin.castSucc_lt_last w).ne (he h)
    refine ⟨fun w => ?_, fun p hp => ?_⟩
    · simp only [rev_F]
      simp only [ih1]
      rcases Fin.eq_castSucc_or_eq_last (n := k + s) w with ⟨w, rfl⟩ | rfl
      · rw [Function.update_of_ne (hlast w), ih1, rev_eval_snoc, dif_pos (by simp)]
        rfl
      · rw [Function.update_self, ih2 _ (fun w => hlast w), hz, dif_neg (by simp), rev_eval_snoc,
          dif_neg (by simp), Bool.false_xor]
    · simp only [rev_F]
      rw [Function.update_of_ne (fun h => hp _ h.symm), ih2 _ (fun w => hp _)]

theorem rev_gates_twoCount {k : ℕ} : ∀ {s : ℕ} (c : rev_BCirc k s) (e : Fin (k + s) → Fin N),
    twoCount (rev_gates c e) ≤ 6 * s
  | _, .nil, _ => le_of_eq rfl
  | _, @rev_BCirc.snoc _ s c g, e => by
    simp only [rev_gates]; rw [twoCount_append]
    have := rev_gates_twoCount c (fun w => e (Fin.castSucc (n := k + s) w))
    have := rev_gateC_twoCount (fun w => e (Fin.castSucc (n := k + s) w)) (e (Fin.last (k + s))) g
    omega

theorem rev_gates_hcount {k : ℕ} : ∀ {s : ℕ} (c : rev_BCirc k s) (e : Fin (k + s) → Fin N),
    hcount (rev_gates c e) ≤ 2 * s
  | _, .nil, _ => le_of_eq rfl
  | _, @rev_BCirc.snoc _ s c g, e => by
    simp only [rev_gates]; rw [hcount_append]
    have := rev_gates_hcount c (fun w => e (Fin.castSucc (n := k + s) w))
    have := rev_gateC_hcount (fun w => e (Fin.castSucc (n := k + s) w)) (e (Fin.last (k + s))) g
    omega

/-! ## Output block and the compiler -/

/-- The gate writing one output: a copy of a wire, or the constant `0`. -/
def rev_outGate {m m' : ℕ} (h : m ≤ m') : Option (Fin m) → rev_BGate m'
  | some w => .copy (Fin.castLE h w)
  | none => .const false

/-- The circuit extended by `o` output gates (output `r` copies wire `outs r`, or is `0`). -/
def rev_addOut {k s : ℕ} (c : rev_BCirc k s) : {o : ℕ} → (Fin o → Option (Fin (k + s))) →
    rev_BCirc k (s + o)
  | 0, _ => c
  | o + 1, outs => rev_BCirc.snoc (s := s + o) (rev_addOut c (fun r => outs (Fin.castSucc r)))
      (rev_outGate (m' := k + (s + o)) (by omega) (outs (Fin.last o)))

/-- The value of output `r`. -/
def rev_outBit {k s o : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool) (outs : Fin o → Option (Fin (k + s)))
    (r : Fin o) : Bool :=
  (outs r).elim false (rev_eval c x)

theorem rev_eval_addOut_wire {k s : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool) :
    ∀ {o : ℕ} (outs : Fin o → Option (Fin (k + s))) (w : Fin (k + s)),
      rev_eval (rev_addOut c outs) x (Fin.castLE (by omega) w) = rev_eval c x w
  | 0, outs, w => rfl
  | o + 1, outs, w => by
    rw [rev_addOut, rev_eval_snoc, dif_pos (by simp; omega)]
    exact rev_eval_addOut_wire c x (fun r => outs (Fin.castSucc r)) w

theorem rev_eval_addOut_out {k s : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool) :
    ∀ {o : ℕ} (outs : Fin o → Option (Fin (k + s))) (r : Fin o),
      rev_eval (rev_addOut c outs) x ⟨k + s + r.val, by omega⟩ = rev_outBit c x outs r
  | 0, outs, r => r.elim0
  | o + 1, outs, r => by
    rw [rev_addOut, rev_eval_snoc]
    by_cases hr : r.val < o
    · rw [dif_pos (by simp; omega)]
      have := rev_eval_addOut_out c x (fun r => outs (Fin.castSucc r)) ⟨r.val, hr⟩
      simp only at this
      rw [this, rev_outBit, rev_outBit]
      congr
    · have hr' : r = Fin.last o := Fin.ext (by simp; omega)
      rw [dif_neg (by simp; omega), hr', rev_outBit]
      cases h : outs (Fin.last o) with
      | none => rfl
      | some w =>
        simp only [rev_outGate, rev_BGate.apply, Option.elim]
        exact rev_eval_addOut_wire c x _ w

/-- The qubit of wire `w` of the extended circuit: register `k + s + o` (inputs, gate wires, outputs). -/
def rev_reg (k s o : ℕ) : Fin (k + (s + o)) → Fin (k + s + o) := Fin.cast (Nat.add_assoc k s o).symm

/-- **The compiler**: register `k + s + o` (`k` inputs, `s` wires = garbage, `o` outputs).  Output
`r` copies wire `outs r` (or stays `0` when `outs r = none`). -/
def rev_compile {k s o : ℕ} (c : rev_BCirc k s) (outs : Fin o → Option (Fin (k + s))) :
    List (Gate (k + s + o)) :=
  rev_gates (rev_addOut c outs) (rev_reg k s o)

theorem rev_in_apply {k s o : ℕ} (x : Fin k → Bool) (p : Fin (k + s + o)) :
    (Fin.append (Fin.append x (fun _ => false)) (fun _ => false) : Basis (k + s + o)) p =
      if h : p.val < k then x ⟨p.val, h⟩ else false := by
  refine Fin.addCases (fun q => ?_) (fun r => ?_) p
  · rw [Fin.append_left]
    refine Fin.addCases (fun q' => ?_) (fun r' => ?_) q
    · rw [Fin.append_left, dif_pos (by simp)]; rfl
    · rw [Fin.append_right, dif_neg (by simp)]
  · rw [Fin.append_right, dif_neg (by simp; omega)]

/-- **Compiler correctness** (`det_EncSpec` shape): on `|x, 0^s, 0^o⟩` the compiled circuit outputs
exactly the basis state `|all wire values, outputs⟩` (the first `k` wire values are `x` itself,
`rev_eval_input`). -/
theorem rev_compile_spec {k s o : ℕ} (c : rev_BCirc k s) (outs : Fin o → Option (Fin (k + s)))
    (x : Fin k → Bool) (y : Basis (k + s + o)) :
    circuitOp (rev_compile c outs) y (Fin.append (Fin.append x (fun _ => false)) (fun _ => false)) =
      if y = Fin.append (rev_eval c x) (rev_outBit c x outs) then 1 else 0 := by
  have hinj : Function.Injective (rev_reg k s o) := Fin.cast_injective _
  obtain ⟨h1, -⟩ := rev_F_spec x (rev_addOut c outs) (rev_reg k s o) hinj
    (Fin.append (Fin.append x (fun _ => false)) (fun _ => false))
    (fun w => by rw [rev_in_apply]; rfl)
  have key : rev_F (rev_addOut c outs) (rev_reg k s o)
      (Fin.append (Fin.append x (fun _ => false)) (fun _ => false)) =
      Fin.append (rev_eval c x) (rev_outBit c x outs) := by
    funext p
    have hp := h1 (Fin.cast (Nat.add_assoc k s o) p)
    have e : rev_reg k s o (Fin.cast (Nat.add_assoc k s o) p) = p := Fin.ext rfl
    rw [e] at hp
    rw [hp]
    refine Fin.addCases (fun q => ?_) (fun r => ?_) p
    · rw [Fin.append_left]
      have := rev_eval_addOut_wire c x outs q
      rw [← this]; rfl
    · rw [Fin.append_right]
      have := rev_eval_addOut_out c x outs r
      rw [← this]; rfl
  rw [rev_compile, rev_gates_perm _ _ hinj, key]

theorem rev_outGate_twoCount {m m' : ℕ} (h : m ≤ m') (ow : Option (Fin m)) {N : ℕ}
    (e : Fin m' → Fin N) (t : Fin N) : twoCount (rev_gateC e t (rev_outGate h ow)) ≤ 1 := by
  cases ow with
  | none => simp [rev_outGate, rev_gateC, twoCount]
  | some w => exact rev_cnot_twoCount _ _

theorem rev_outGate_hcount {m m' : ℕ} (h : m ≤ m') (ow : Option (Fin m)) {N : ℕ}
    (e : Fin m' → Fin N) (t : Fin N) : hcount (rev_gateC e t (rev_outGate h ow)) = 0 := by
  cases ow with
  | none => simp [rev_outGate, rev_gateC, hcount]
  | some w => exact rev_cnot_hcount _ _

theorem rev_addOut_counts {k s : ℕ} (c : rev_BCirc k s) {N : ℕ} :
    ∀ {o : ℕ} (outs : Fin o → Option (Fin (k + s))) (e : Fin (k + (s + o)) → Fin N),
      twoCount (rev_gates (rev_addOut c outs) e) ≤ 6 * s + o ∧
        hcount (rev_gates (rev_addOut c outs) e) ≤ 2 * s
  | 0, outs, e => ⟨rev_gates_twoCount c e, rev_gates_hcount c e⟩
  | o + 1, outs, e => by
    obtain ⟨ih1, ih2⟩ := rev_addOut_counts c (fun r => outs (Fin.castSucc r))
      (fun w => e (Fin.castSucc (n := k + (s + o)) w))
    simp only [rev_addOut, rev_gates]
    rw [twoCount_append, hcount_append, rev_outGate_hcount]
    have := rev_outGate_twoCount (m' := k + (s + o)) (by omega) (outs (Fin.last o))
      (fun w => e (Fin.castSucc (n := k + (s + o)) w)) (e (Fin.last (k + (s + o))))
    constructor <;> omega

/-- **Gate counts**: at most `6` two-qubit gates per classical gate (Toffoli = 6 CNOTs) plus one CNOT
per output, and at most `2` Hadamards per classical gate (only `AND` uses any). -/
theorem rev_compile_twoCount {k s o : ℕ} (c : rev_BCirc k s) (outs : Fin o → Option (Fin (k + s))) :
    twoCount (rev_compile c outs) ≤ 6 * s + o :=
  (rev_addOut_counts c outs (rev_reg k s o)).1

theorem rev_compile_hcount {k s o : ℕ} (c : rev_BCirc k s) (outs : Fin o → Option (Fin (k + s))) :
    hcount (rev_compile c outs) ≤ 2 * s :=
  (rev_addOut_counts c outs (rev_reg k s o)).2

end Compile

/-! ## Hook-up to the detector's encoder hypothesis `det_EncSpec` -/

section Detector

variable {m v : ℕ}

/-- One witness block `v + w`: index bit `i` copies wire `p i`, the `w` ancillas stay `0`. -/
def rev_blk (w : ℕ) (p : Fin v → Fin m) : Fin (v + w) → Option (Fin m) :=
  Fin.append (fun i => some (p i)) (fun _ => none)

/-- The output map for the detector layout: three blocks `|var j t, 0^w⟩`, `t = 0, 1, 2`, the index
bits of block `t` copied from wires `pos t`. -/
def rev_detOuts (w : ℕ) (pos : Fin 3 → Fin v → Fin m) : Fin (v + w + (v + w) + (v + w)) → Option (Fin m) :=
  Fin.append (Fin.append (rev_blk w (pos 0)) (rev_blk w (pos 1))) (rev_blk w (pos 2))

theorem rev_elim_append {α : Type*} {a b : ℕ} (A : Fin a → Option α) (B : Fin b → Option α)
    (f : α → Bool) :
    (fun r => (Fin.append A B r).elim false f) =
      Fin.append (fun i => (A i).elim false f) (fun i => (B i).elim false f) := by
  funext r
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

theorem rev_detOuts_bits {k s w : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool)
    (pos : Fin 3 → Fin v → Fin (k + s)) :
    rev_outBit c x (rev_detOuts w pos) = det_in3 w (fun t i => rev_eval c x (pos t i)) := by
  have e : rev_outBit c x (rev_detOuts w pos) = fun r => (rev_detOuts w pos r).elim false (rev_eval c x) :=
    rfl
  rw [e, rev_detOuts, rev_elim_append, rev_elim_append]
  simp only [rev_blk, rev_elim_append]
  rfl

theorem rev_eval_split {k s : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool) :
    rev_eval c x = Fin.append x (rightPart (rev_eval c x)) := by
  funext p
  refine Fin.addCases (fun q => ?_) (fun r => ?_) p
  · rw [Fin.append_left, rev_eval_input c x _ (by simp)]; rfl
  · rw [Fin.append_right]; rfl

/-- **The detector's encoder hypothesis, discharged.**  Let `c` be a classical circuit on the
`u`-bit clause index `j` whose wires `pos t i` carry the bits of `var j t` (the `t`-th variable of
clause `j`).  Then the compiled circuit `rev_compile c (rev_detOuts w pos)` on exactly the register
`u + g + 3(v + w)` of `Detector.lean` satisfies `det_EncSpec`, with garbage `gar j` = the values of
the `g` gate wires of `c` on input `j`. -/
theorem rev_det_EncSpec {u g w : ℕ} (c : rev_BCirc u g) (var : Basis u → Fin 3 → Basis v)
    (pos : Fin 3 → Fin v → Fin (u + g))
    (hpos : ∀ j t i, rev_eval c j (pos t i) = var j t i) :
    det_EncSpec (w := w) (rev_compile c (rev_detOuts w pos)) var (fun j => rightPart (rev_eval c j)) := by
  intro j y
  show circuitOp _ y (Fin.append (Fin.append j (fun _ => false)) (fun _ => false)) = _
  rw [rev_compile_spec, rev_detOuts_bits, ← rev_eval_split]
  have hv : (fun t i => rev_eval c j (pos t i)) = var j := by
    funext t i; exact hpos j t i
  rw [hv]

/-- Gate counts of the detector encoder: `≤ 6g + 3(v + w)` two-qubit gates, `≤ 2g` Hadamards. -/
theorem rev_det_counts {u g w : ℕ} (c : rev_BCirc u g) (pos : Fin 3 → Fin v → Fin (u + g)) :
    twoCount (rev_compile c (rev_detOuts w pos)) ≤ 6 * g + (v + w + (v + w) + (v + w)) ∧
      hcount (rev_compile c (rev_detOuts w pos)) ≤ 2 * g :=
  ⟨rev_compile_twoCount c _, rev_compile_hcount c _⟩

end Detector

/-! ## Hook-up to `DetectorCircuit.dc_EncSpec` (index, garbage, three witness blocks, three sign bits) -/

section DetectorCircuit

variable {v : ℕ}

/-- The output map for the `dc_EncSpec` layout `K + 3` (`K = 3(v + w)`): the three witness blocks
(`rev_detOuts`), then the three sign bits copied from wires `spos 0, spos 1, spos 2`. -/
def rev_dcOuts {m : ℕ} (w : ℕ) (pos : Fin 3 → Fin v → Fin m) (spos : Fin 3 → Fin m) :
    Fin (v + w + (v + w) + (v + w) + 3) → Option (Fin m) :=
  Fin.append (rev_detOuts w pos) (fun t => some (spos t))

/-- **The encoder** for `dc_EncSpec`: the compiler output, on the register `u + g + K + 3` (the same
type as `u + g + (K + 3)`, definitionally; no relabelling of qubits). -/
def rev_dcEnc {u g : ℕ} (w : ℕ) (c : rev_BCirc u g) (pos : Fin 3 → Fin v → Fin (u + g))
    (spos : Fin 3 → Fin (u + g)) : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)) :=
  rev_compile (k := u) (s := g) (o := v + w + (v + w) + (v + w) + 3) c (rev_dcOuts w pos spos)

theorem rev_dcOuts_bits {k s w : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool)
    (pos : Fin 3 → Fin v → Fin (k + s)) (spos : Fin 3 → Fin (k + s)) :
    rev_outBit c x (rev_dcOuts w pos spos) =
      Fin.append (det_in3 w (fun t i => rev_eval c x (pos t i))) (fun t => rev_eval c x (spos t)) := by
  have e : rev_outBit c x (rev_dcOuts w pos spos) =
      fun r => (rev_dcOuts w pos spos r).elim false (rev_eval c x) := rfl
  rw [e, rev_dcOuts, rev_elim_append, ← rev_detOuts_bits]
  rfl

/-- **`dc_EncSpec`, discharged.**  If the classical circuit `c` on the `u`-bit clause index has wires
`pos t i` carrying the bits of `var j t` and wires `spos t` carrying `sgn j t`, then the compiled
encoder `rev_dcEnc w c pos spos` satisfies `dc_EncSpec` with garbage `gar j` = the `g` gate-wire
values of `c` on input `j`. -/
theorem rev_dc_EncSpec {u g w : ℕ} (c : rev_BCirc u g) (var : Basis u → Fin 3 → Basis v)
    (sgn : Basis u → Fin 3 → Bool) (pos : Fin 3 → Fin v → Fin (u + g)) (spos : Fin 3 → Fin (u + g))
    (hpos : ∀ j t i, rev_eval c j (pos t i) = var j t i)
    (hspos : ∀ j t, rev_eval c j (spos t) = sgn j t) :
    dc_EncSpec (w := w) (rev_dcEnc w c pos spos) var sgn (fun j => rightPart (rev_eval c j)) := by
  intro j y
  have hin : ∀ p, dc_encIn (v := v) (w := w) u g j p =
      if h : p.val < u then j ⟨p.val, h⟩ else false := by
    intro p
    unfold dc_encIn det_fullIn
    refine Fin.addCases (fun q => ?_) (fun r => ?_) p
    · rw [Fin.append_left, rev_in_apply]; rfl
    · rw [Fin.append_right, dif_neg (by simp; omega)]
  have hin' : dc_encIn (v := v) (w := w) u g j =
      (Fin.append (m := u + g) (n := v + w + (v + w) + (v + w) + 3)
        (Fin.append j (fun _ => false)) (fun _ => false) : Basis (u + g + (v + w + (v + w) + (v + w) + 3))) := by
    funext p
    rw [hin p, rev_in_apply (s := g) (o := v + w + (v + w) + (v + w) + 3) j p]
  have hout : dc_encOut (w := w) var sgn (fun j => rightPart (rev_eval c j)) j =
      Fin.append (rev_eval c j) (rev_outBit c j (rev_dcOuts w pos spos)) := by
    rw [rev_dcOuts_bits, rev_eval_split c j]
    have hv : (fun t i => Fin.append j (rightPart (rev_eval c j)) (pos t i)) = var j := by
      funext t i; rw [← rev_eval_split]; exact hpos j t i
    have hs : (fun t => Fin.append j (rightPart (rev_eval c j)) (spos t)) = sgn j := by
      funext t; rw [← rev_eval_split]; exact hspos j t
    rw [hv, hs, dc_encOut, Fin.append_assoc]
    rw [← rev_eval_split]
    rfl
  rw [hin', hout]
  exact rev_compile_spec c (rev_dcOuts w pos spos) j y

/-- Gate counts of the `dc_EncSpec` encoder: `≤ 6g + 3(v + w) + 3` two-qubit gates, `≤ 2g`
Hadamards.  (The `3w` ancilla outputs actually cost nothing, so `6g + 3v + 3` would also hold; that
sharper bound is not proved here.) -/
theorem rev_dc_counts {u g w : ℕ} (c : rev_BCirc u g) (pos : Fin 3 → Fin v → Fin (u + g))
    (spos : Fin 3 → Fin (u + g)) :
    twoCount (rev_dcEnc w c pos spos) ≤ 6 * g + (v + w + (v + w) + (v + w) + 3) ∧
      hcount (rev_dcEnc w c pos spos) ≤ 2 * g :=
  ⟨rev_compile_twoCount c _, rev_compile_hcount c _⟩

end DetectorCircuit

end EthFollowup.Quantum
