/-
# The three-copy detector: product formula, soundness for ANY guessed circuit, completeness

`research/quantum-lb/notes.md` §2 ("Build the detector") and §3 ("Soundness for ANY guessed
circuit").  Written against `Circuit`, `AcceptanceStructural`, `AcceptanceSemantic`, `EPRSum`.
`sorry`-free, no new axioms; all helper names carry a `det_` prefix.

## Layout
* Two blocks: register `Fin (n + m)`; a circuit `A` on block 1 is `liftUC m A` (`Fin.castAdd`), a
  circuit `B` on block 2 is `det_shiftC n B` (`Fin.natAdd`).  Basis states `Fin.append x₁ x₂`.
* Three blocks `(a + b) + c`: `det_par3 C1 C2 C3 = liftUC c (liftUC b C1 ++ det_shiftC a C2) ++
  det_shiftC (a + b) C3`.
* One copy of the witness circuit `W : List (Gate (v + w))`: `v` index qubits, `w` ancillas;
  input `det_in w i = |i, 0^w⟩`; output qubit `o`.  `det_pW W o i = pacc W o |i,0⟩`.
* Abstract 3-CNF over `J` clauses: `var j t : Basis v`, `sgn j t : Bool`; literal `t` of clause `j`
  is true under `a` iff `a (var j t) = sgn j t`.
* Full detector register `(u + g) + 3(v + w)`: clause index `j` (`u` qubits), encoder garbage
  (`g` qubits), the three copies.  `det_detector Enc W = Enc ++ det_shiftC (u+g) (det_par3 W W W)`.

## Main results
* `det_tensor2`, `det_amplitude_par3` — amplitudes of circuits on disjoint blocks factorise.
* `det_prob_tensor2`, `det_prob_par3` — probabilities of product events factorise.
* `det_circuitOp_unit` (every circuit is unitary), `det_col_norm`, `det_pW_mem_Icc`,
  `det_pOut_false` (`Pr[out = 0] = 1 - p_W`).
* `det_soundness` (ARBITRARY `W`), `det_pD_pos_of_violated`, `det_completeness`,
  `det_completeness'`, `det_sum_pD_eq_zero_iff`.
* `det_pD_eq_prob`, `det_detector_prob`, `det_detector_pacc`, `det_detector_amplitude` — `p_D(j)` is
  the detector's event / acceptance probability, hence one amplitude.  Hypotheses: the encoder
  spec `det_EncSpec` (basis `|j,0,0⟩ ↦ |j, gar j, var j 0,0, var j 1,0, var j 2,0⟩`) and, for the
  `pacc`/amplitude forms, a circuit `R` acting as a basis permutation `π` that writes the
  violation event into a flag qubit `f` (the reversible AND step; its gate-level construction from
  the gate set is not done here).
-/
import EthFollowup.Quantum.AcceptanceSemantic
import EthFollowup.Quantum.EPRSum

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

open scoped BigOperators Matrix
open Finset

/-! ## 1. Circuits on disjoint blocks: the tensor lemma -/

/-- Embed a gate on `m` qubits into `n + m` qubits via `Fin.natAdd n` (the LAST `m` qubits). -/
def det_shift {m : ℕ} (n : ℕ) : Gate m → Gate (n + m)
  | .one g q => .one g (Fin.natAdd n q)
  | .two g a b h => .two g (Fin.natAdd n a) (Fin.natAdd n b)
      (fun hc => h (Fin.natAdd_injective m n hc))

/-- Shift a whole circuit onto the last `m` qubits of `n + m`. -/
def det_shiftC {m : ℕ} (n : ℕ) (C : List (Gate m)) : List (Gate (n + m)) := C.map (det_shift n)

theorem det_castAdd_ne_natAdd {n u : ℕ} (q : Fin n) (i : Fin u) : Fin.castAdd u q ≠ Fin.natAdd n i :=
  fun h => epr_natAdd_ne_castAdd i q h.symm

theorem det_shift_op {n m : ℕ} (g : Gate m) (y' y : Basis (n + m)) :
    (det_shift n g).op y' y =
      g.op (rightPart y') (rightPart y) * if leftPart y' = leftPart y then 1 else 0 := by
  cases g with
  | one g q =>
    simp only [det_shift, Gate.op, Matrix.of_apply]
    have hc : (∀ p, p ≠ Fin.natAdd n q → y' p = y p) ↔
        (∀ p, p ≠ q → rightPart y' p = rightPart y p) ∧ leftPart y' = leftPart y := by
      constructor
      · intro h
        exact ⟨fun p hp => h _ (fun he => hp (Fin.natAdd_injective m n he)),
          funext fun i => h _ (det_castAdd_ne_natAdd i q)⟩
      · rintro ⟨h1, h2⟩ p hp
        induction p using Fin.addCases with
        | left i => exact congrFun h2 i
        | right p => exact h1 p (fun he => hp (he ▸ rfl))
    by_cases h1 : ∀ p, p ≠ q → rightPart y' p = rightPart y p
    · by_cases h2 : leftPart y' = leftPart y
      · rw [if_pos (hc.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]; rfl
      · rw [if_neg (fun h => h2 (hc.1 h).2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hc.1 h).1), if_neg h1, zero_mul]
  | two g a b h =>
    simp only [det_shift, Gate.op, Matrix.of_apply]
    have hc : (∀ p, p ≠ Fin.natAdd n a → p ≠ Fin.natAdd n b → y' p = y p) ↔
        (∀ p, p ≠ a → p ≠ b → rightPart y' p = rightPart y p) ∧ leftPart y' = leftPart y := by
      constructor
      · intro h
        exact ⟨fun p hp hq => h _ (fun he => hp (Fin.natAdd_injective m n he))
          (fun he => hq (Fin.natAdd_injective m n he)),
          funext fun i => h _ (det_castAdd_ne_natAdd i a) (det_castAdd_ne_natAdd i b)⟩
      · rintro ⟨h1, h2⟩ p hp hq
        induction p using Fin.addCases with
        | left i => exact congrFun h2 i
        | right p => exact h1 p (fun he => hp (he ▸ rfl)) (fun he => hq (he ▸ rfl))
    by_cases h1 : ∀ p, p ≠ a → p ≠ b → rightPart y' p = rightPart y p
    · by_cases h2 : leftPart y' = leftPart y
      · rw [if_pos (hc.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]; rfl
      · rw [if_neg (fun h => h2 (hc.1 h).2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hc.1 h).1), if_neg h1, zero_mul]

theorem det_appendEquiv_apply {n m : ℕ} (x : Basis n) (b : Basis m) :
    (Fin.appendEquiv n m) (x, b) = Fin.append x b := rfl

/-- Sum over a register `n + m` = double sum over the two blocks. -/
theorem det_sum_append {n m : ℕ} {M : Type*} [AddCommMonoid M] (F : Basis (n + m) → M) :
    ∑ y, F y = ∑ y1 : Basis n, ∑ y2 : Basis m, F (Fin.append y1 y2) := by
  rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]; rfl

/-- **Shifted `E` acts as `I ⊗ M`**: `⟨b',x'| shift(E) |b,x⟩ = ⟨x'|E|x⟩ · [b' = b]`. -/
theorem det_shiftC_op {n m : ℕ} (E : List (Gate m)) (y' y : Basis (n + m)) :
    circuitOp (det_shiftC n E) y' y =
      circuitOp E (rightPart y') (rightPart y) * if leftPart y' = leftPart y then 1 else 0 := by
  induction E generalizing y' y with
  | nil =>
    simp only [det_shiftC, List.map_nil, circuitOp, List.foldl_nil, Matrix.one_apply,
      basis_eq_iff_parts y y']
    split_ifs <;> simp_all
  | cons g E ih =>
    rw [show det_shiftC n (g :: E) = det_shift n g :: det_shiftC n E from rfl, epr_circuitOp_cons,
      epr_circuitOp_cons, Matrix.mul_apply, Matrix.mul_apply, det_sum_append]
    simp only [ih, det_shift_op, leftPart_append, rightPart_append]
    rw [Finset.sum_eq_single (leftPart y') (fun x _ hx => Finset.sum_eq_zero fun b _ => by
        rw [if_neg (Ne.symm hx)]; ring) (by simp)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [if_pos rfl, ↓reduceIte]; ring

/-- **Tensor lemma (two blocks)**: `A` on the first `n` qubits and `B` on the last `m` qubits act
as `A ⊗ B` on basis states: `⟨y₁y₂| A⊗B |x₁x₂⟩ = ⟨y₁|A|x₁⟩·⟨y₂|B|x₂⟩`. -/
theorem det_tensor2 {n m : ℕ} (A : List (Gate n)) (B : List (Gate m)) (x1 y1 : Basis n)
    (x2 y2 : Basis m) :
    circuitOp (liftUC m A ++ det_shiftC n B) (Fin.append y1 y2) (Fin.append x1 x2) =
      circuitOp A y1 x1 * circuitOp B y2 x2 := by
  rw [circuitOp_append, Matrix.mul_apply, det_sum_append]
  simp only [det_shiftC_op, liftUC_op, leftPart_append, rightPart_append]
  rw [Finset.sum_eq_single y1 (fun z _ hz => Finset.sum_eq_zero fun b _ => by
      rw [if_neg (Ne.symm hz)]; ring) (by simp)]
  rw [Finset.sum_eq_single x2 (fun z _ hz => by rw [if_neg hz]; ring) (by simp)]
  simp only [if_pos rfl, ↓reduceIte]; ring

theorem det_amplitude_tensor2 {n m : ℕ} (A : List (Gate n)) (B : List (Gate m)) (x1 y1 : Basis n)
    (x2 y2 : Basis m) :
    amplitude (liftUC m A ++ det_shiftC n B) (Fin.append x1 x2) (Fin.append y1 y2) =
      amplitude A x1 y1 * amplitude B x2 y2 :=
  det_tensor2 A B x1 y1 x2 y2

/-- Three circuits on three disjoint consecutive blocks `a + b + c`. -/
def det_par3 {a b c : ℕ} (C1 : List (Gate a)) (C2 : List (Gate b)) (C3 : List (Gate c)) :
    List (Gate (a + b + c)) :=
  liftUC c (liftUC b C1 ++ det_shiftC a C2) ++ det_shiftC (a + b) C3

/-- **Tensor lemma (three blocks)**. -/
theorem det_amplitude_par3 {a b c : ℕ} (C1 : List (Gate a)) (C2 : List (Gate b)) (C3 : List (Gate c))
    (x1 y1 : Basis a) (x2 y2 : Basis b) (x3 y3 : Basis c) :
    amplitude (det_par3 C1 C2 C3) (Fin.append (Fin.append x1 x2) x3) (Fin.append (Fin.append y1 y2) y3) =
      amplitude C1 x1 y1 * amplitude C2 x2 y2 * amplitude C3 x3 y3 := by
  rw [det_par3, det_amplitude_tensor2, det_amplitude_tensor2]

/-! ## 2. Event probabilities and their product formula -/

/-- `Pr[the measured output y satisfies P]` for circuit `C` on basis input `x`. -/
noncomputable def det_prob {N : ℕ} (C : List (Gate N)) (x : Basis N) (P : Basis N → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => P y = true), Complex.normSq (amplitude C x y)

theorem det_prob_nonneg {N : ℕ} (C : List (Gate N)) (x : Basis N) (P : Basis N → Bool) :
    0 ≤ det_prob C x P :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- `pacc` is the probability of the event "flag qubit reads 1". -/
theorem det_pacc_eq_prob {N : ℕ} (C : List (Gate N)) (f : Fin N) (x : Basis N) :
    pacc C f x = det_prob C x (fun y => y f) := rfl

/-- **Product formula (two blocks)**: for an event that is a conjunction of an event on block 1
and an event on block 2, the probability factorises. -/
theorem det_prob_tensor2 {n m : ℕ} (A : List (Gate n)) (B : List (Gate m)) (x1 : Basis n)
    (x2 : Basis m) (P : Basis n → Bool) (Q : Basis m → Bool) :
    det_prob (liftUC m A ++ det_shiftC n B) (Fin.append x1 x2)
        (fun y => P (leftPart y) && Q (rightPart y)) =
      det_prob A x1 P * det_prob B x2 Q := by
  simp only [det_prob, Finset.sum_filter]
  rw [det_sum_append, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
  rw [det_amplitude_tensor2, Complex.normSq_mul]
  simp only [leftPart_append, rightPart_append]
  cases P y1 <;> cases Q y2 <;> simp

/-- **Product formula (three blocks)**. -/
theorem det_prob_par3 {a b c : ℕ} (C1 : List (Gate a)) (C2 : List (Gate b)) (C3 : List (Gate c))
    (x1 : Basis a) (x2 : Basis b) (x3 : Basis c)
    (P1 : Basis a → Bool) (P2 : Basis b → Bool) (P3 : Basis c → Bool) :
    det_prob (det_par3 C1 C2 C3) (Fin.append (Fin.append x1 x2) x3)
        (fun y => (P1 (leftPart (leftPart y)) && P2 (rightPart (leftPart y))) && P3 (rightPart y)) =
      det_prob C1 x1 P1 * det_prob C2 x2 P2 * det_prob C3 x3 P3 := by
  rw [det_par3, det_prob_tensor2 _ _ _ _ (fun z => P1 (leftPart z) && P2 (rightPart z)) P3,
    det_prob_tensor2]

/-- A circuit on the last block, input `|l, x⟩`: the probability of an event equals that of the
sliced event for the circuit alone (the first block stays `l`). -/
theorem det_prob_shift {n m : ℕ} (B : List (Gate m)) (l : Basis n) (x : Basis m)
    (Ev : Basis (n + m) → Bool) :
    det_prob (det_shiftC n B) (Fin.append l x) Ev = det_prob B x (fun z => Ev (Fin.append l z)) := by
  simp only [det_prob, Finset.sum_filter]
  rw [det_sum_append, Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [amplitude, det_shiftC_op, leftPart_append, rightPart_append, if_pos rfl, ↓reduceIte, mul_one]
  · intro l' _ hl
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [amplitude, det_shiftC_op, leftPart_append, rightPart_append, if_neg hl, mul_zero,
      map_zero, ite_self]
  · simp

/-- A prefix circuit that maps basis input `x0` to basis output `x1` exactly (a classical
reversible step) can be dropped: amplitudes of `Enc ++ X` from `x0` are those of `X` from `x1`. -/
theorem det_amplitude_after_basis {N : ℕ} (Enc X : List (Gate N)) (x0 x1 : Basis N)
    (hEnc : ∀ y, circuitOp Enc y x0 = if y = x1 then 1 else 0) (y : Basis N) :
    amplitude (Enc ++ X) x0 y = amplitude X x1 y := by
  rw [amplitude, circuitOp_append, Matrix.mul_apply]
  simp only [hEnc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem det_prob_after_basis {N : ℕ} (Enc X : List (Gate N)) (x0 x1 : Basis N)
    (hEnc : ∀ y, circuitOp Enc y x0 = if y = x1 then 1 else 0) (P : Basis N → Bool) :
    det_prob (Enc ++ X) x0 P = det_prob X x1 P := by
  simp only [det_prob, det_amplitude_after_basis Enc X x0 x1 hEnc]

/-- A suffix circuit `R` acting as a basis permutation `π` (a classical reversible computation of
the event into the flag qubit `f`) turns an event probability into an acceptance probability. -/
theorem det_pacc_after_perm {N : ℕ} (X R : List (Gate N)) (π : Basis N ≃ Basis N)
    (hR : ∀ y z, circuitOp R y z = if y = π z then 1 else 0) (f : Fin N) (Ev : Basis N → Bool)
    (hπ : ∀ z, π z f = Ev z) (x : Basis N) :
    pacc (X ++ R) f x = det_prob X x Ev := by
  have ha : ∀ y, amplitude (X ++ R) x y = amplitude X x (π.symm y) := by
    intro y
    rw [amplitude, circuitOp_append, Matrix.mul_apply]
    simp only [hR, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (π.symm y) (fun z _ hz => if_neg (fun h => hz (by rw [h]; simp)))
      (by simp)]
    rw [if_pos (by simp)]; rfl
  simp only [pacc, det_prob, Finset.sum_filter, ha]
  rw [← π.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.symm_apply_apply, hπ]

/-! ## 3. Unitarity: every circuit preserves the norm of basis columns -/

theorem det_bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

theorem det_op1_eq {n : ℕ} (u : G1) (q : Fin n) : (Gate.one u q).op = op1 (n := n) u.mat q.val := by
  ext s' s; simp only [Gate.op, op1, Matrix.of_apply, vq_val, Fin.val_ne_iff]

theorem det_op2_eq {n : ℕ} (u : G2) (a b : Fin n) (h : a ≠ b) :
    (Gate.two u a b h).op = op2 (n := n) u.mat a.val b.val := by
  ext s' s; simp only [Gate.op, op2, Matrix.of_apply, vq_val, Fin.val_ne_iff]

theorem det_op1_conj {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (q : Fin n) :
    (op1 (n := n) A q.val)ᴴ = op1 Aᴴ q.val := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, op1, Matrix.of_apply, vq_val, Fin.val_ne_iff]
  have hc : (∀ p : Fin n, p ≠ q → s p = s' p) ↔ (∀ p : Fin n, p ≠ q → s' p = s p) :=
    ⟨fun h p hp => (h p hp).symm, fun h p hp => (h p hp).symm⟩
  by_cases h : ∀ p : Fin n, p ≠ q → s' p = s p
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, star_zero]

theorem det_op2_conj {n : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) (a b : Fin n) :
    (op2 (n := n) A a.val b.val)ᴴ = op2 Aᴴ a.val b.val := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, op2, Matrix.of_apply, vq_val, Fin.val_ne_iff]
  have hc : (∀ p : Fin n, p ≠ a → p ≠ b → s p = s' p) ↔ (∀ p : Fin n, p ≠ a → p ≠ b → s' p = s p) :=
    ⟨fun h p hp hp' => (h p hp hp').symm, fun h p hp hp' => (h p hp hp').symm⟩
  by_cases h : ∀ p : Fin n, p ≠ a → p ≠ b → s' p = s p
  · rw [if_pos (hc.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, star_zero]

theorem det_op1_unit {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1) (q : Fin n) :
    (op1 (n := n) A q.val)ᴴ * op1 A q.val = 1 := by
  rw [det_op1_conj]
  ext s x
  rw [op1_mul_apply]
  simp only [op1, Matrix.of_apply, vq_val, Function.update_self, Fin.val_ne_iff]
  have hc : ∀ c, (∀ p : Fin n, p ≠ q → Function.update s q c p = x p) ↔
      (∀ p : Fin n, p ≠ q → s p = x p) :=
    fun c => forall_congr' fun p => imp_congr_right fun hp => by rw [Function.update_of_ne hp]
  simp only [hc]
  by_cases h : ∀ p : Fin n, p ≠ q → s p = x p
  · simp only [if_pos h, sum_bool_mul, hA, Matrix.one_apply]
    have hsx : (bit (s q) = bit (x q)) ↔ s = x := by
      constructor
      · intro hb; funext p
        by_cases hp : p = q
        · subst hp; exact det_bit_inj hb
        · exact h p hp
      · rintro rfl; rfl
    simp only [hsx]
  · rw [Matrix.one_apply, if_neg (fun (he : s = x) => h fun p _ => he ▸ rfl)]
    simp [h]

theorem det_sum_bool2_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    ∑ c : Bool × Bool, A i (bit2 c.1 c.2) * B (bit2 c.1 c.2) j = (A * B) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  have h0 : bit2 false false = 0 := rfl
  have h1 : bit2 false true = 1 := rfl
  have h2 : bit2 true false = 2 := rfl
  have h3 : bit2 true true = 3 := rfl
  rw [h0, h1, h2, h3]; ring

theorem det_op2_unit {n : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : Aᴴ * A = 1) (a b : Fin n)
    (hab : a ≠ b) : (op2 (n := n) A a.val b.val)ᴴ * op2 A a.val b.val = 1 := by
  rw [det_op2_conj]
  ext s x
  rw [op2_mul_apply _ _ _ hab]
  simp only [op2, Matrix.of_apply, vq_val, Function.update_self, Fin.val_ne_iff,
    Function.update_of_ne hab]
  have hc : ∀ c : Bool × Bool, (∀ p : Fin n, p ≠ a → p ≠ b →
      Function.update (Function.update s a c.1) b c.2 p = x p) ↔
      (∀ p : Fin n, p ≠ a → p ≠ b → s p = x p) :=
    fun c => forall_congr' fun p => imp_congr_right fun hp => imp_congr_right fun hq => by
      rw [Function.update_of_ne hq, Function.update_of_ne hp]
  simp only [hc]
  by_cases h : ∀ p : Fin n, p ≠ a → p ≠ b → s p = x p
  · simp only [if_pos h, det_sum_bool2_mul, hA, Matrix.one_apply]
    have hsx : (bit2 (s a) (s b) = bit2 (x a) (x b)) ↔ s = x := by
      constructor
      · intro hb; obtain ⟨h1, h2⟩ := bit2_inj hb; funext p
        by_cases hp : p = a
        · subst hp; exact h1
        by_cases hq : p = b
        · subst hq; exact h2
        exact h p hp hq
      · rintro rfl; rfl
    simp only [hsx]
  · rw [Matrix.one_apply, if_neg (fun (he : s = x) => h fun p _ _ => he ▸ rfl)]
    simp [h]

theorem det_star_ω_mul : star ω * ω = 1 := by
  rw [star_ω]; linear_combination (-1 : ℂ) * ω_four

theorem det_r2_mul : r2 * r2 = 1 / 2 := by
  rw [r2, ← mul_inv, ← sq, sqrt2_sq]; norm_num

theorem det_star_r2 : star r2 = r2 := by simp [r2]

theorem det_conj_r2_sq : (starRingEnd ℂ) r2 * r2 + (starRingEnd ℂ) r2 * r2 = 1 := by
  rw [show (starRingEnd ℂ) r2 = star r2 from rfl, det_star_r2, det_r2_mul]; norm_num

theorem det_conj_ω_mul : (starRingEnd ℂ) ω * ω = 1 := det_star_ω_mul

theorem det_ω_mul_conj : ω * (starRingEnd ℂ) ω = 1 := by rw [mul_comm]; exact det_star_ω_mul

theorem det_G1_unit (u : G1) : (u.mat)ᴴ * u.mat = 1 := by
  have h1 := det_star_ω_mul
  have h2 := det_r2_mul
  have h3 := det_star_r2
  cases u <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [G1.mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1, h2, h3,
      det_conj_r2_sq, det_conj_ω_mul, det_ω_mul_conj]

theorem det_G2_unit (u : G2) : (u.mat)ᴴ * u.mat = 1 := by
  have h2 := det_r2_mul
  have h3 := det_star_r2
  cases u <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [G2.mat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, h2, h3,
      det_conj_r2_sq]

/-- **Every gate is unitary.** -/
theorem det_gate_unit {n : ℕ} (g : Gate n) : (g.op)ᴴ * g.op = 1 := by
  cases g with
  | one u q => rw [det_op1_eq]; exact det_op1_unit _ (det_G1_unit u) q
  | two u a b h => rw [det_op2_eq]; exact det_op2_unit _ (det_G2_unit u) a b h

/-- **Every circuit is unitary** (`U^† U = 1`). -/
theorem det_circuitOp_unit {n : ℕ} (C : List (Gate n)) : (circuitOp C)ᴴ * circuitOp C = 1 := by
  induction C with
  | nil => simp [circuitOp]
  | cons g C ih =>
    rw [epr_circuitOp_cons, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (circuitOp C)ᴴ, ih, Matrix.one_mul, det_gate_unit]

/-- **Normalisation**: the output distribution of a circuit on a basis input sums to `1`. -/
theorem det_col_norm {n : ℕ} (C : List (Gate n)) (x : Basis n) :
    ∑ y, Complex.normSq (amplitude C x y) = 1 := by
  have h := congrFun (congrFun (det_circuitOp_unit C) x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  push_cast
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, amplitude, Matrix.conjTranspose_apply]; rfl

/-- `Pr[P] + Pr[¬P] = 1`. -/
theorem det_prob_add_not {N : ℕ} (C : List (Gate N)) (x : Basis N) (P : Basis N → Bool) :
    det_prob C x P + det_prob C x (fun y => !P y) = 1 := by
  simp only [det_prob, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← det_col_norm C x]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases P y <;> simp

theorem det_prob_le_one {N : ℕ} (C : List (Gate N)) (x : Basis N) (P : Basis N → Bool) :
    det_prob C x P ≤ 1 := by
  have := det_prob_add_not C x P
  have := det_prob_nonneg C x (fun y => !P y)
  linarith

/-! ## 4. One copy of the witness circuit `W` -/

section Copy

variable {v w : ℕ}

/-- The input `|i, 0^w⟩` of a witness circuit: `v` index qubits, `w` ancillas set to `0`. -/
def det_in (w : ℕ) (i : Basis v) : Basis (v + w) := Fin.append i (fun _ => false)

/-- `Pr[W(i)` reads `b` on the output qubit `o]`. -/
noncomputable def det_pOut (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) (b : Bool) : ℝ :=
  det_prob W (det_in w i) (fun y => decide (y o = b))

/-- `p_W(i) = Pr[W(i)` outputs `1]`, as the acceptance probability `pacc` on input `|i,0⟩`. -/
noncomputable def det_pW (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) : ℝ :=
  pacc W o (det_in w i)

theorem det_pW_eq_pOut (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) :
    det_pW W o i = det_pOut W o i true := by
  simp only [det_pW, det_pOut, det_pacc_eq_prob]
  congr 1

theorem det_pOut_nonneg (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) (b : Bool) :
    0 ≤ det_pOut W o i b := det_prob_nonneg _ _ _

/-- `Pr[out = 0] = 1 - p_W` (needs unitarity). -/
theorem det_pOut_false (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) :
    det_pOut W o i false = 1 - det_pW W o i := by
  rw [det_pW_eq_pOut, eq_sub_iff_add_eq, add_comm]
  have h := det_prob_add_not W (det_in w i) (fun y => decide (y o = true))
  have he : (fun y : Basis (v + w) => !decide (y o = true)) = fun y => decide (y o = false) := by
    funext y; cases y o <;> rfl
  rw [he] at h
  exact h

/-- **`p_W(i) ∈ [0,1]`.** -/
theorem det_pW_mem_Icc (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) :
    0 ≤ det_pW W o i ∧ det_pW W o i ≤ 1 :=
  ⟨pacc_nonneg _ _ _, by rw [det_pW_eq_pOut]; exact det_prob_le_one _ _ _⟩

/-- `Pr[out = b] = 0 ↔ ` the literal "output = !b" is forced. -/
theorem det_pOut_eq_zero_iff (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) (b : Bool) :
    det_pOut W o i b = 0 ↔ det_pW W o i = (if b then 0 else 1) := by
  cases b
  · rw [det_pOut_false]; simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> intro h <;> linarith
  · rw [← det_pW_eq_pOut]; simp

end Copy

/-! ## 5. The three-copy detector and soundness / completeness -/

section Detector

variable {v w : ℕ} {J : Type*}

/-- **The per-clause detector probability**
`p_D(j) = ∏_{t<3} Pr[copy t of W on input var j t outputs ¬sgn j t]`
(literal `t` of clause `j` is "variable `var j t` has value `sgn j t`"; it is false iff the output
bit is `!sgn j t`). -/
noncomputable def det_pD (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (j : J) : ℝ :=
  ∏ t : Fin 3, det_pOut W o (var j t) (!sgn j t)

/-- The one-sided assignment read off an arbitrary `W`: `a(i) = [p_W(i) = 1]`. -/
noncomputable def det_assign (W : List (Gate (v + w))) (o : Fin (v + w)) (i : Basis v) : Bool :=
  decide (det_pW W o i = 1)

/-- Assignment `a` satisfies clause `j`: some literal `t` has `a (var j t) = sgn j t`. -/
def det_sat (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (a : Basis v → Bool) (j : J) : Prop :=
  ∃ t : Fin 3, a (var j t) = sgn j t

theorem det_pD_nonneg (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (j : J) : 0 ≤ det_pD W o var sgn j :=
  Finset.prod_nonneg fun t _ => det_pOut_nonneg _ _ _ _

/-- **Soundness, one clause, for an ARBITRARY circuit `W`**: `p_D(j) = 0` forces some literal of
clause `j` true under `a(i) = [p_W(i) = 1]`. -/
theorem det_sound_clause (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (j : J)
    (h : det_pD W o var sgn j = 0) : det_sat var sgn (det_assign W o) j := by
  obtain ⟨t, -, ht⟩ := Finset.prod_eq_zero_iff.1 h
  refine ⟨t, ?_⟩
  rw [det_pOut_eq_zero_iff] at ht
  unfold det_assign
  cases hs : sgn j t <;> simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at ht <;> simp [ht]

/-- **Soundness**: if every clause has `p_D(j) = 0`, then `a(i) = [p_W(i) = 1]` satisfies every
clause — for an arbitrary circuit `W`. -/
theorem det_soundness (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool)
    (h : ∀ j, det_pD W o var sgn j = 0) : ∀ j, det_sat var sgn (det_assign W o) j :=
  fun j => det_sound_clause W o var sgn j (h j)

/-- **Rejection of a violated clause** (contrapositive strengthening): if all three literals of
clause `j` are false under `a(i) = [p_W(i) = 1]`, then `p_D(j) > 0`. -/
theorem det_pD_pos_of_violated (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (j : J)
    (h : ¬ det_sat var sgn (det_assign W o) j) : 0 < det_pD W o var sgn j := by
  rcases (det_pD_nonneg W o var sgn j).lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (det_sound_clause W o var sgn j heq.symm) h

/-- **Completeness**: if `W` computes the assignment `a` exactly (`p_W(i) = [a i]`) and `a`
satisfies every clause, then `p_D(j) = 0` for every clause. -/
theorem det_completeness (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (a : Basis v → Bool)
    (hW : ∀ i, det_pW W o i = if a i then 1 else 0)
    (hsat : ∀ j, det_sat var sgn a j) : ∀ j, det_pD W o var sgn j = 0 := by
  intro j
  obtain ⟨t, ht⟩ := hsat j
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  rw [det_pOut_eq_zero_iff, hW, ht]
  cases sgn j t <;> rfl

/-- **Completeness, `{0,1}` form**: if every `p_W(i) ∈ {0,1}` and the read-off assignment
`a(i) = [p_W(i) = 1]` satisfies every clause, then `p_D ≡ 0`. -/
theorem det_completeness' (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool)
    (h01 : ∀ i, det_pW W o i = 0 ∨ det_pW W o i = 1)
    (hsat : ∀ j, det_sat var sgn (det_assign W o) j) : ∀ j, det_pD W o var sgn j = 0 := by
  refine det_completeness W o var sgn (det_assign W o) (fun i => ?_) hsat
  unfold det_assign
  rcases h01 i with h | h <;> simp [h]

/-- **`Σ_j p_D(j) = 0 ↔ ∀ j, p_D(j) = 0`** (non-negativity). -/
theorem det_sum_pD_eq_zero_iff [Fintype J] (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) :
    ∑ j, det_pD W o var sgn j = 0 ↔ ∀ j, det_pD W o var sgn j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => det_pD_nonneg W o var sgn j)]
  simp

/-- **The detector's verdict**: `Σ_j p_D(j) = 0` iff the read-off assignment satisfies every
clause, provided (for `←`) `W` is exact (`p_W ∈ {0,1}`); `→` holds for arbitrary `W`. -/
theorem det_sum_pD_eq_zero_imp_sat [Fintype J] (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool)
    (h : ∑ j, det_pD W o var sgn j = 0) : ∀ j, det_sat var sgn (det_assign W o) j :=
  det_soundness W o var sgn ((det_sum_pD_eq_zero_iff W o var sgn).1 h)

theorem det_sat_imp_sum_pD_eq_zero [Fintype J] (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (a : Basis v → Bool)
    (hW : ∀ i, det_pW W o i = if a i then 1 else 0)
    (hsat : ∀ j, det_sat var sgn a j) : ∑ j, det_pD W o var sgn j = 0 :=
  (det_sum_pD_eq_zero_iff W o var sgn).2 (det_completeness W o var sgn a hW hsat)

end Detector

/-! ## 6. `p_D(j)` IS the three-copy circuit's event probability -/

section Circuit

variable {v w : ℕ}

/-- The three copies' joint input `|var j 0, 0⟩ |var j 1, 0⟩ |var j 2, 0⟩`. -/
def det_in3 (w : ℕ) (x : Fin 3 → Basis v) : Basis (v + w + (v + w) + (v + w)) :=
  Fin.append (Fin.append (det_in w (x 0)) (det_in w (x 1))) (det_in w (x 2))

/-- The "clause violated" event on the three copies' joint output: copy `t`'s output bit equals
`!s t` (literal `t` false) for all three `t`. -/
def det_violEvent (o : Fin (v + w)) (s : Fin 3 → Bool) (y : Basis (v + w + (v + w) + (v + w))) : Bool :=
  (decide (leftPart (leftPart y) o = !s 0) && decide (rightPart (leftPart y) o = !s 1)) &&
    decide (rightPart y o = !s 2)

/-- **`p_D(j)` is the probability that the three-copy circuit `W ⊗ W ⊗ W` (copies on disjoint
blocks) on input `|var j 0,0⟩|var j 1,0⟩|var j 2,0⟩` outputs a violation pattern.** -/
theorem det_pD_eq_prob {J : Type*} (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : J → Fin 3 → Basis v) (sgn : J → Fin 3 → Bool) (j : J) :
    det_pD W o var sgn j = det_prob (det_par3 W W W) (det_in3 w (var j)) (det_violEvent o (sgn j)) := by
  have h := det_prob_par3 W W W (det_in w (var j 0)) (det_in w (var j 1)) (det_in w (var j 2))
    (fun z => decide (z o = !sgn j 0)) (fun z => decide (z o = !sgn j 1))
    (fun z => decide (z o = !sgn j 2))
  rw [det_pD, Fin.prod_univ_three]
  exact h.symm

/-- The full detector register `(u + g) + K`: clause index `j` (`u` qubits), encoder garbage
(`g` qubits), and the three copies' work registers (`K = 3(v + w)` qubits). -/
def det_fullIn (u g : ℕ) (j : Basis u) : Basis (u + g + (v + w + (v + w) + (v + w))) :=
  Fin.append (Fin.append j (fun _ => false)) (fun _ => false)

/-- The detector's event on the full register: it reads the clause index `j'` from the index
register and tests the violation pattern for clause `j'` on the three copies' outputs. -/
def det_fullEvent {u g : ℕ} (o : Fin (v + w)) (sgn : Basis u → Fin 3 → Bool)
    (y : Basis (u + g + (v + w + (v + w) + (v + w)))) : Bool :=
  det_violEvent o (sgn (leftPart (leftPart y))) (rightPart y)

/-- The detector circuit: the encoder `Enc`, then the three copies of `W` on the work registers. -/
def det_detector {u g : ℕ} (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (W : List (Gate (v + w))) : List (Gate (u + g + (v + w + (v + w) + (v + w)))) :=
  Enc ++ det_shiftC (u + g) (det_par3 W W W)

/-- **The encoder hypothesis** (a classical reversible computation, to be discharged by a separate
encoder construction): on the basis input `|j, 0^g, 0^K⟩` the circuit `Enc` outputs exactly the basis
state `|j, gar j, var j 0, 0^w, var j 1, 0^w, var j 2, 0^w⟩`. -/
def det_EncSpec {u g : ℕ} (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (var : Basis u → Fin 3 → Basis v) (gar : Basis u → Basis g) : Prop :=
  ∀ (j : Basis u) (y : Basis (u + g + (v + w + (v + w) + (v + w)))),
    circuitOp Enc y (det_fullIn u g j) =
      if y = Fin.append (Fin.append j (gar j)) (det_in3 w (var j)) then 1 else 0

/-- **The detector event probability equals the product formula**: under the encoder hypothesis,
`Pr[detector event on input |j,0,0⟩] = p_D(j) = ∏_t Pr[literal t false]`. -/
theorem det_detector_prob {u g : ℕ} (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : det_EncSpec (w := w) Enc var gar) (j : Basis u) :
    det_prob (det_detector Enc W) (det_fullIn u g j) (det_fullEvent o sgn) = det_pD W o var sgn j := by
  rw [det_detector, det_prob_after_basis _ _ _ _ (hEnc j), det_prob_shift, det_pD_eq_prob]
  simp only [det_fullEvent, leftPart_append, rightPart_append]

/-- **The detector acceptance probability is `p_D(j)`** (with a flag qubit `f`): if a further
circuit `R` acts as a basis permutation `π` that writes the detector event into qubit `f`
(the classical reversible "literal-false indicators AND-ed into the detector qubit" step), then
`pacc (detector ++ R) f |j,0,0⟩ = p_D(j)`; by `acceptance_eq_amplitude` this is one amplitude. -/
theorem det_detector_pacc {u g : ℕ} (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : det_EncSpec (w := w) Enc var gar)
    (R : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (π : Basis (u + g + (v + w + (v + w) + (v + w))) ≃ Basis (u + g + (v + w + (v + w) + (v + w))))
    (hR : ∀ y z, circuitOp R y z = if y = π z then 1 else 0)
    (f : Fin (u + g + (v + w + (v + w) + (v + w))))
    (hπ : ∀ z, π z f = det_fullEvent o sgn z) (j : Basis u) :
    pacc (det_detector Enc W ++ R) f (det_fullIn u g j) = det_pD W o var sgn j := by
  rw [det_pacc_after_perm _ R π hR f _ hπ, det_detector_prob Enc W o var sgn gar hEnc]

/-- **`p_D(j)` as ONE exact amplitude** of the circuit `C · CNOT_{f→r} · C†`, `C = detector ++ R`. -/
theorem det_detector_amplitude {u g : ℕ} (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : det_EncSpec (w := w) Enc var gar)
    (R : List (Gate (u + g + (v + w + (v + w) + (v + w)))))
    (π : Basis (u + g + (v + w + (v + w) + (v + w))) ≃ Basis (u + g + (v + w + (v + w) + (v + w))))
    (hR : ∀ y z, circuitOp R y z = if y = π z then 1 else 0)
    (f : Fin (u + g + (v + w + (v + w) + (v + w))))
    (hπ : ∀ z, π z f = det_fullEvent o sgn z) (j : Basis u) :
    amplitude (accCircuit (det_detector Enc W ++ R) f) (ext0 (det_fullIn u g j))
        (ext1 (det_fullIn u g j)) = (det_pD W o var sgn j : ℂ) := by
  rw [acceptance_eq_amplitude, det_detector_pacc Enc W o var sgn gar hEnc R π hR f hπ]

end Circuit

end EthFollowup.Quantum
