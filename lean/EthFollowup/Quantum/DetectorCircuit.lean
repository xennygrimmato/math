/-
# The detector as an explicit gate-level circuit, and `Σ_j p_D(j)` as ONE amplitude

`research/quantum-lb/notes.md` §2.  Written against `Circuit`, `AcceptanceStructural`,
`AcceptanceSemantic`, `EPRSum`, `Detector` (none of them edited).  `sorry`-free, no new axioms; all
names carry a `dc_` prefix.

## Contents
1. **Monomial / permutation circuits.**  `dc_Mono C F φ` (`|x⟩ ↦ φ x |F x⟩`), `dc_Perm C F`
   (`circuitOp C y x = [y = F x]`), composition (`dc_mono_append`, `dc_perm_append`), the general
   lemma `dc_perm_of_gates` (every gate a basis permutation ⟹ the circuit is, by `dc_permFun`),
   and the gate lemmas `dc_X_perm`, `dc_CNOT_perm` (control = first qubit, as in `G2.mat`),
   `dc_T_mono`, `dc_Tdg_mono`; `dc_perm_injective` (by unitarity).
2. **Toffoli, exactly.**  `dc_toffoli a b c = H c ++ dc_ccz a b c ++ H c` with the 7-`T` phase
   network `dc_ccz` (`T a, T b, T c, CX(a,b), T†b, CX(b,c), T c, CX(a,c), T†c, CX(b,c), T†c,
   CX(a,b), CX(a,c)`; 6 CNOTs, phase `ω^{4abc} = (-1)^{abc}`: `dc_ccz_mono`).
   `dc_toffoli_perm`: `circuitOp (dc_toffoli a b c ..) y x =
   if y = Function.update x c (xor (x c) (x a && x b)) then 1 else 0`.  6 two-qubit gates, 2 `H`.
3. **The AND step and the detector.**  Register `u + g + K + 3 + 2` (`K = 3(v+w)`): index, garbage,
   three copies, three sign qubits, ancilla, flag.  `dc_R` = 3 CNOTs (copy output → sign qubit) +
   `Toffoli(s₀,s₁;anc)` + `Toffoli(anc,s₂;flag)` (15 two-qubit gates); `dc_R_perm`, `dc_Rfun_flag`
   (the flag = `det_violEvent`).  The encoder hypothesis is `dc_EncSpec` (it also writes the three
   sign bits).  `dc_detector_pacc`, `dc_detector_amplitude`: `p_D(j)` is the acceptance
   probability / ONE amplitude, with NO `R`/`π` hypotheses (only `dc_EncSpec`).
   (The committed `det_detector_amplitude` cannot be instantiated directly: on its register
   `u + g + K` there is no free flag qubit, and no basis permutation can make a fixed qubit equal
   to the event on ALL basis states unless the event has exactly half density; and the signs
   `sgn j t` must be available in qubits.  Hence the new register with 3 sign qubits + anc + flag.)
4. **EPR glue.**  `dc_bigCircuit Enc W o = eprCircuit (relabel (accCircuit (dc_detector Enc W o) flag))`
   on `(u + m) + u` qubits, `m = g + K + 3 + 2 + 1`.
   `dc_sum_pD_eq_amplitude`: `(Σ_j p_D(j) : ℂ) = 2^u · amplitude bigCircuit (eprIn 0^m) (eprIn t)`,
   `t = 0^{m-1}1`.  `dc_twoCount_bigCircuit`: `≤ 9·twoCount W + 3·twoCount Enc + 2u + 46`;
   `dc_hcount_bigCircuit`: `= 6·hcount W + 2·hcount Enc + 2u + 8`.
   `dc_sum_pD_eq_zero_iff_amplitude`, `dc_soundness_amplitude` (arbitrary `W`),
   `dc_completeness_amplitude`.
-/
import EthFollowup.Quantum.Detector

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

open scoped BigOperators Matrix
open Finset

/-! ## 1. Monomial (phase-permutation) circuits and basis permutations -/

section Mono

variable {n : ℕ}

/-- `C` is a **monomial** circuit: it maps basis state `|x⟩` to `φ x · |F x⟩`. -/
def dc_Mono (C : List (Gate n)) (F : Basis n → Basis n) (φ : Basis n → ℂ) : Prop :=
  ∀ y x, circuitOp C y x = if y = F x then φ x else 0

/-- `C` acts on basis states as the map `F`: `circuitOp C y x = [y = F x]`. -/
def dc_Perm (C : List (Gate n)) (F : Basis n → Basis n) : Prop :=
  ∀ y x, circuitOp C y x = if y = F x then 1 else 0

theorem dc_perm_iff_mono (C : List (Gate n)) (F : Basis n → Basis n) :
    dc_Perm C F ↔ dc_Mono C F (fun _ => 1) := Iff.rfl

theorem dc_mono_congr {C : List (Gate n)} {F F' : Basis n → Basis n} {φ φ' : Basis n → ℂ}
    (h : dc_Mono C F φ) (hF : ∀ x, F x = F' x) (hφ : ∀ x, φ x = φ' x) : dc_Mono C F' φ' := by
  intro y x; rw [h, hF, hφ]

theorem dc_mono_nil : dc_Mono ([] : List (Gate n)) id (fun _ => 1) := by
  intro y x; simp [circuitOp, Matrix.one_apply]

theorem dc_mono_append {A B : List (Gate n)} {F G : Basis n → Basis n} {φ ψ : Basis n → ℂ}
    (hA : dc_Mono A F φ) (hB : dc_Mono B G ψ) :
    dc_Mono (A ++ B) (G ∘ F) (fun x => φ x * ψ (F x)) := by
  intro y x
  rw [circuitOp_append, Matrix.mul_apply, Finset.sum_eq_single (F x)]
  · rw [hA, hB]; by_cases h : y = G (F x) <;> simp [h, mul_comm]
  · intro z _ hz; rw [hA, if_neg hz, mul_zero]
  · simp

theorem dc_mono_cons {g : Gate n} {l : List (Gate n)} {F G : Basis n → Basis n} {φ ψ : Basis n → ℂ}
    (hg : dc_Mono [g] F φ) (hl : dc_Mono l G ψ) :
    dc_Mono (g :: l) (G ∘ F) (fun x => φ x * ψ (F x)) :=
  dc_mono_append hg hl

theorem dc_perm_append {A B : List (Gate n)} {F G : Basis n → Basis n}
    (hA : dc_Perm A F) (hB : dc_Perm B G) : dc_Perm (A ++ B) (G ∘ F) :=
  dc_mono_congr (dc_mono_append hA hB) (fun _ => rfl) (fun _ => mul_one 1)

/-- The composite basis map of a list of gates, each acting by `σ g`. -/
def dc_permFun (σ : Gate n → Basis n → Basis n) : List (Gate n) → Basis n → Basis n
  | [] => id
  | g :: l => dc_permFun σ l ∘ σ g

/-- **If every gate of `C` acts as a basis permutation, so does `C`** (by the composite map). -/
theorem dc_perm_of_gates (σ : Gate n → Basis n → Basis n) :
    ∀ C : List (Gate n), (∀ g ∈ C, dc_Perm [g] (σ g)) → dc_Perm C (dc_permFun σ C)
  | [], _ => dc_mono_nil
  | g :: l, h =>
    dc_perm_append (A := [g]) (h g (List.mem_cons_self ..))
      (dc_perm_of_gates σ l fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

theorem dc_eq_update_iff (y x : Basis n) (q : Fin n) (c : Bool) :
    y = Function.update x q c ↔ (∀ p, p ≠ q → y p = x p) ∧ y q = c := by
  constructor
  · rintro rfl; exact ⟨fun p hp => Function.update_of_ne hp _ _, by simp⟩
  · rintro ⟨h1, h2⟩; funext p
    by_cases hp : p = q
    · subst hp; simp [h2]
    · rw [Function.update_of_ne hp]; exact h1 p hp

/-- A one-qubit gate whose matrix is monomial (`u (bit a) (bit b) = [a = σ b]·ψ b`). -/
theorem dc_mono_one (u : G1) (q : Fin n) (σ : Bool → Bool) (ψ : Bool → ℂ)
    (hu : ∀ a b, u.mat (bit a) (bit b) = if a = σ b then ψ b else 0) :
    dc_Mono [Gate.one u q] (fun x => Function.update x q (σ (x q))) (fun x => ψ (x q)) := by
  intro y x
  rw [epr_circuitOp_single]
  simp only [Gate.op, Matrix.of_apply, hu, dc_eq_update_iff]
  by_cases h1 : ∀ p, p ≠ q → y p = x p
  · by_cases h2 : y q = σ (x q) <;> simp [h1, h2]
  · simp [h1]

theorem dc_X_entry (a b : Bool) : G1.X.mat (bit a) (bit b) = if a = !b then 1 else 0 := by
  cases a <;> cases b <;> simp [G1.mat, bit]

theorem dc_T_entry (a b : Bool) : G1.T.mat (bit a) (bit b) = if a = b then ω ^ b.toNat else 0 := by
  cases a <;> cases b <;> simp [G1.mat, bit]

theorem dc_star_ω : star ω = ω ^ 7 := by
  rw [star_ω, show ω ^ 7 = ω ^ 4 * ω ^ 3 by ring, ω_four]; ring

theorem dc_Tdg_entry (a b : Bool) :
    G1.Tdg.mat (bit a) (bit b) = if a = b then ω ^ (7 * b.toNat) else 0 := by
  cases a <;> cases b <;> simp [G1.mat, bit, dc_star_ω]

theorem dc_H_entry (a b : Bool) : G1.H.mat (bit a) (bit b) = if a && b then -r2 else r2 := by
  cases a <;> cases b <;> simp [G1.mat, bit]

/-- **`X` on qubit `q`**: `|x⟩ ↦ |x with q flipped⟩`. -/
theorem dc_X_perm (q : Fin n) :
    dc_Perm [Gate.one G1.X q] (fun x => Function.update x q (!x q)) :=
  dc_mono_one _ q (fun b => !b) (fun _ => 1) dc_X_entry

/-- `T` on qubit `q`: `|x⟩ ↦ ω^{x_q} |x⟩`. -/
theorem dc_T_mono (q : Fin n) :
    dc_Mono [Gate.one G1.T q] id (fun x => ω ^ (x q).toNat) :=
  dc_mono_congr (dc_mono_one _ q id (fun b => ω ^ b.toNat) dc_T_entry)
    (fun x => by simp) (fun _ => rfl)

/-- `T†` on qubit `q`: `|x⟩ ↦ ω^{7 x_q} |x⟩`. -/
theorem dc_Tdg_mono (q : Fin n) :
    dc_Mono [Gate.one G1.Tdg q] id (fun x => ω ^ (7 * (x q).toNat)) :=
  dc_mono_congr (dc_mono_one _ q id (fun b => ω ^ (7 * b.toNat)) dc_Tdg_entry)
    (fun x => by simp) (fun _ => rfl)

theorem dc_eq_update2_iff (y x : Basis n) (a b : Fin n) (hab : a ≠ b) (c : Bool) :
    y = Function.update x b c ↔ (∀ p, p ≠ a → p ≠ b → y p = x p) ∧ y a = x a ∧ y b = c := by
  rw [dc_eq_update_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun p hp _ => h1 p ‹_›, h1 a hab, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => ?_, h3⟩
    by_cases hpa : p = a
    · subst hpa; exact h2
    · exact h1 p hpa hp

/-- **`CNOT` (control `a`, target `b`)**: `|x⟩ ↦ |x with b xor= x_a⟩`. -/
theorem dc_CNOT_perm (a b : Fin n) (h : a ≠ b) :
    dc_Perm [Gate.two G2.CNOT a b h] (fun x => Function.update x b (xor (x b) (x a))) := by
  intro y x
  rw [epr_circuitOp_single]
  simp only [Gate.op, Matrix.of_apply, CNOT_entry, dc_eq_update2_iff y x a b h]
  by_cases h1 : ∀ p, p ≠ a → p ≠ b → y p = x p
  · by_cases h2 : y a = x a ∧ y b = xor (x b) (x a) <;> simp [h1, h2]
  · simp [h1]

theorem dc_perm_cons {g : Gate n} {l : List (Gate n)} {F G : Basis n → Basis n}
    (hg : dc_Perm [g] F) (hl : dc_Perm l G) : dc_Perm (g :: l) (G ∘ F) :=
  dc_perm_append (A := [g]) hg hl

/-- A circuit acting as a basis map `F` is a bijection on basis states (`F` is injective, by
unitarity). -/
theorem dc_perm_injective {R : List (Gate n)} {F : Basis n → Basis n} (hR : dc_Perm R F) :
    Function.Injective F := by
  intro z1 z2 h
  by_contra hne
  have hu := congrFun (congrFun (det_circuitOp_unit R) z1) z2
  have hR' : ∀ y x, circuitOp R y x = if y = F x then 1 else 0 := hR
  rw [Matrix.mul_apply, Matrix.one_apply, if_neg hne] at hu
  simp only [Matrix.conjTranspose_apply, hR', h] at hu
  simp at hu

/-- **A basis-permutation suffix turns an event probability into an acceptance probability**:
if `R` acts as the basis map `F`, then `pacc (X ++ R) f x = Pr_X[x; (F z) f]`. -/
theorem dc_pacc_after_perm (X R : List (Gate n)) (F : Basis n → Basis n) (hR : dc_Perm R F)
    (f : Fin n) (x : Basis n) : pacc (X ++ R) f x = det_prob X x (fun z => F z f) := by
  have hinj := dc_perm_injective hR
  exact det_pacc_after_perm X R (Equiv.ofBijective F ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩)
    (fun y z => hR y z) f _ (fun z => rfl) x

/-- A circuit on the first block, input `|x, l⟩`: event probabilities slice. -/
theorem dc_prob_lift {m : ℕ} (B : List (Gate n)) (x : Basis n) (l : Basis m)
    (Ev : Basis (n + m) → Bool) :
    det_prob (liftUC m B) (Fin.append x l) Ev = det_prob B x (fun z => Ev (Fin.append z l)) := by
  simp only [det_prob, Finset.sum_filter]
  rw [det_sum_append]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [amplitude, liftUC_op, leftPart_append, rightPart_append]
  · intro l' _ hl
    simp only [amplitude, liftUC_op, leftPart_append, rightPart_append, if_neg hl, mul_zero,
      map_zero, ite_self]
  · simp

end Mono

/-! ## 2. The Toffoli gate, exactly (7 `T`/`T†`, 6 `CNOT`, 2 `H`) -/

section Toffoli

variable {n : ℕ}

/-- The doubly-controlled `Z` as a phase network: `T a, T b, T c, CX(a,b), T†b, CX(b,c), T c,
CX(a,c), T†c, CX(b,c), T†c, CX(a,b), CX(a,c)`.  Phase exponent (mod 8):
`a + b + c − (a⊕b) + (a⊕b⊕c) − (b⊕c) − (a⊕c) = 4abc`. -/
def dc_ccz (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : List (Gate n) :=
  [Gate.one G1.T a, Gate.one G1.T b, Gate.one G1.T c,
   Gate.two G2.CNOT a b hab, Gate.one G1.Tdg b,
   Gate.two G2.CNOT b c hbc, Gate.one G1.T c,
   Gate.two G2.CNOT a c hac, Gate.one G1.Tdg c,
   Gate.two G2.CNOT b c hbc, Gate.one G1.Tdg c,
   Gate.two G2.CNOT a b hab, Gate.two G2.CNOT a c hac]

/-- **The Toffoli gate** (controls `a`, `b`; target `c`): `H c, CCZ(a,b,c), H c`. -/
def dc_toffoli (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : List (Gate n) :=
  [Gate.one G1.H c] ++ dc_ccz a b c hab hac hbc ++ [Gate.one G1.H c]

theorem dc_ω_pow_mod (k : ℕ) : ω ^ k = ω ^ (k % 8) := by
  have h8 : ω ^ 8 = 1 := by
    rw [show ω ^ 8 = (ω ^ 4) ^ 2 by ring, ω_four]; norm_num
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, h8, one_pow, one_mul]

theorem dc_ccz_mono (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dc_Mono (dc_ccz a b c hab hac hbc) id (fun x => if x a && x b && x c then -1 else 1) := by
  have h := dc_mono_cons (dc_T_mono a) <| dc_mono_cons (dc_T_mono b) <|
    dc_mono_cons (dc_T_mono c) <| dc_mono_cons (dc_CNOT_perm a b hab) <|
    dc_mono_cons (dc_Tdg_mono b) <| dc_mono_cons (dc_CNOT_perm b c hbc) <|
    dc_mono_cons (dc_T_mono c) <| dc_mono_cons (dc_CNOT_perm a c hac) <|
    dc_mono_cons (dc_Tdg_mono c) <| dc_mono_cons (dc_CNOT_perm b c hbc) <|
    dc_mono_cons (dc_Tdg_mono c) <| dc_mono_cons (dc_CNOT_perm a b hab) <|
    dc_mono_cons (dc_CNOT_perm a c hac) dc_mono_nil
  refine dc_mono_congr h ?_ ?_
  · intro x
    funext p
    simp only [Function.comp_apply, id]
    by_cases hpa : p = a
    · subst hpa
      simp [Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    by_cases hpb : p = b
    · subst hpb
      simp [Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    by_cases hpc : p = c
    · subst hpc
      simp [Function.update_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    simp [Function.update_apply, hpa, hpb, hpc]
  · intro x
    simp only [Function.comp_apply, id, Function.update_self, Function.update_of_ne hab,
      Function.update_of_ne hac, Function.update_of_ne hbc, Function.update_of_ne hab.symm,
      Function.update_of_ne hac.symm, Function.update_of_ne hbc.symm, mul_one, one_mul, ← pow_add]
    rw [dc_ω_pow_mod]
    cases x a <;> cases x b <;> cases x c <;> norm_num [ω_four]

theorem dc_r2_sq : r2 ^ 2 = 1 / 2 := by rw [sq]; exact det_r2_mul

/-- **The Toffoli gate acts exactly as the classical Toffoli map**:
`|x⟩ ↦ |x with c xor= (x_a ∧ x_b)⟩`. -/
theorem dc_toffoli_perm (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dc_Perm (dc_toffoli a b c hab hac hbc)
      (fun x => Function.update x c (xor (x c) (x a && x b))) := by
  intro y x
  unfold dc_toffoli
  rw [circuitOp_append, circuitOp_append, epr_circuitOp_single, det_op1_eq, op1_mul_apply]
  have hD : ∀ z, (circuitOp (dc_ccz a b c hab hac hbc) * op1 (n := n) G1.H.mat c.val) z x =
      (if z a && z b && z c then -1 else 1) * op1 (n := n) G1.H.mat c.val z x := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [dc_ccz_mono a b c hab hac hbc z z]; simp
    · intro z' _ hz; rw [dc_ccz_mono a b c hab hac hbc z z']; simp [Ne.symm hz]
    · simp
  simp only [hD]
  simp only [op1, Matrix.of_apply, vq_val, Fin.val_ne_iff]
  have hcond : ∀ β, (∀ p, p ≠ c → Function.update y c β p = x p) ↔ (∀ p, p ≠ c → y p = x p) :=
    fun β => forall_congr' fun p => imp_congr_right fun hp => by rw [Function.update_of_ne hp]
  simp only [hcond, Function.update_self, Function.update_of_ne hac, Function.update_of_ne hbc,
    dc_H_entry, dc_eq_update_iff]
  by_cases h1 : ∀ p, p ≠ c → y p = x p
  · have ha := h1 a hac
    have hb := h1 b hbc
    simp only [h1, if_true, true_and, ha, hb, Fintype.sum_bool]
    simp only [ne_eq] at h1
    cases y c <;> cases x c <;> cases x a <;> cases x b <;> simp [if_pos h1] <;> ring_nf <;> simp [dc_r2_sq]
  · simp [h1]

end Toffoli

/-! ## 3. The reversible AND step `R` and the detector with no `R`/`π` hypotheses

Register of the detector, `M = u + g + K + 3 + 2` with `K = 3(v + w)` (left-associated sums):
* `[0, u)`: the clause index `j`;  `[u, u+g)`: encoder garbage;
* `[u+g, u+g+K)`: the three copies of `W`, each `|var j t, 0^w⟩` (as in `Detector.lean`);
* `[u+g+K, u+g+K+3)`: the three **sign qubits** `sgn j 0, sgn j 1, sgn j 2` (written by the encoder);
* `u+g+K+3`: an AND ancilla `anc`;  `u+g+K+4`: the **flag** qubit.

`R = CX(out₀ → s₀), CX(out₁ → s₁), CX(out₂ → s₂), Toffoli(s₀, s₁; anc), Toffoli(anc, s₂; flag)`:
after the CNOTs, `s_t = sgn_t ⊕ out_t` = "literal `t` false"; the Toffolis AND them into the flag. -/

section Detector

variable {u g v w : ℕ}

/-- Output qubit of copy 0 of `W` in the detector register. -/
def dc_c0 (u g : ℕ) (o : Fin (v + w)) : Fin (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.castAdd 2 (Fin.castAdd 3 (Fin.natAdd (u + g) (Fin.castAdd (v + w) (Fin.castAdd (v + w) o))))
/-- Output qubit of copy 1. -/
def dc_c1 (u g : ℕ) (o : Fin (v + w)) : Fin (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.castAdd 2 (Fin.castAdd 3 (Fin.natAdd (u + g) (Fin.castAdd (v + w) (Fin.natAdd (v + w) o))))
/-- Output qubit of copy 2. -/
def dc_c2 (u g : ℕ) (o : Fin (v + w)) : Fin (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.castAdd 2 (Fin.castAdd 3 (Fin.natAdd (u + g) (Fin.natAdd (v + w + (v + w)) o)))
/-- Sign qubit `t`. -/
def dc_s (u g v w : ℕ) (t : Fin 3) : Fin (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.castAdd 2 (Fin.natAdd (u + g + (v + w + (v + w) + (v + w))) t)
/-- The AND ancilla. -/
def dc_anc (u g v w : ℕ) : Fin (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.natAdd (u + g + (v + w + (v + w) + (v + w)) + 3) 0
/-- The flag qubit. -/
def dc_flag (u g v w : ℕ) : Fin (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.natAdd (u + g + (v + w + (v + w) + (v + w)) + 3) 1

section Ne
variable (u g : ℕ) (o : Fin (v + w))
theorem dc_c0_ne_s (t : Fin 3) : dc_c0 u g o ≠ dc_s u g v w t := by
  intro h; have := congrArg Fin.val h; have := o.isLt; simp [dc_c0, dc_s] at *; omega
theorem dc_c1_ne_s (t : Fin 3) : dc_c1 u g o ≠ dc_s u g v w t := by
  intro h; have := congrArg Fin.val h; have := o.isLt; simp [dc_c1, dc_s] at *; omega
theorem dc_c2_ne_s (t : Fin 3) : dc_c2 u g o ≠ dc_s u g v w t := by
  intro h; have := congrArg Fin.val h; have := o.isLt; simp [dc_c2, dc_s] at *; omega
theorem dc_s_ne_s {t t' : Fin 3} (h : t ≠ t') : dc_s u g v w t ≠ dc_s u g v w t' := by
  intro h'; have := congrArg Fin.val h'; simp [dc_s] at this; exact h (Fin.ext this)
theorem dc_s_ne_anc (t : Fin 3) : dc_s u g v w t ≠ dc_anc u g v w := by
  intro h; have := congrArg Fin.val h; have := t.isLt; simp [dc_s, dc_anc] at *; omega
theorem dc_s_ne_flag (t : Fin 3) : dc_s u g v w t ≠ dc_flag u g v w := by
  intro h; have := congrArg Fin.val h; have := t.isLt; simp [dc_s, dc_flag] at *; omega
theorem dc_anc_ne_flag : dc_anc u g v w ≠ dc_flag u g v w := by
  intro h; have := congrArg Fin.val h; simp [dc_anc, dc_flag] at *
end Ne

/-- **The reversible AND step** (3 `CNOT`s + 2 Toffolis = 15 two-qubit gates). -/
def dc_R (u g : ℕ) (o : Fin (v + w)) : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3 + 2)) :=
  [Gate.two G2.CNOT (dc_c0 u g o) (dc_s u g v w 0) (dc_c0_ne_s u g o 0),
   Gate.two G2.CNOT (dc_c1 u g o) (dc_s u g v w 1) (dc_c1_ne_s u g o 1),
   Gate.two G2.CNOT (dc_c2 u g o) (dc_s u g v w 2) (dc_c2_ne_s u g o 2)] ++
  dc_toffoli (dc_s u g v w 0) (dc_s u g v w 1) (dc_anc u g v w) (dc_s_ne_s u g (by decide))
    (dc_s_ne_anc u g 0) (dc_s_ne_anc u g 1) ++
  dc_toffoli (dc_anc u g v w) (dc_s u g v w 2) (dc_flag u g v w) (dc_s_ne_anc u g 2).symm
    (dc_anc_ne_flag u g) (dc_s_ne_flag u g 2)

/-- The basis map of `R`. -/
def dc_Rfun (u g : ℕ) (o : Fin (v + w)) (x : Basis (u + g + (v + w + (v + w) + (v + w)) + 3 + 2)) :
    Basis (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  let x1 := Function.update x (dc_s u g v w 0) (xor (x (dc_s u g v w 0)) (x (dc_c0 u g o)))
  let x2 := Function.update x1 (dc_s u g v w 1) (xor (x1 (dc_s u g v w 1)) (x1 (dc_c1 u g o)))
  let x3 := Function.update x2 (dc_s u g v w 2) (xor (x2 (dc_s u g v w 2)) (x2 (dc_c2 u g o)))
  let x4 := Function.update x3 (dc_anc u g v w)
    (xor (x3 (dc_anc u g v w)) (x3 (dc_s u g v w 0) && x3 (dc_s u g v w 1)))
  Function.update x4 (dc_flag u g v w)
    (xor (x4 (dc_flag u g v w)) (x4 (dc_anc u g v w) && x4 (dc_s u g v w 2)))

/-- **`R` is the classical reversible map `dc_Rfun`** (no hypothesis). -/
theorem dc_R_perm (u g : ℕ) (o : Fin (v + w)) : dc_Perm (dc_R u g o) (dc_Rfun u g o) := by
  unfold dc_R
  exact dc_mono_congr (dc_perm_append (dc_perm_append (dc_perm_cons (dc_CNOT_perm _ _ _) <|
    dc_perm_cons (dc_CNOT_perm _ _ _) <| dc_perm_cons (dc_CNOT_perm _ _ _) dc_mono_nil)
    (dc_toffoli_perm _ _ _ _ _ _)) (dc_toffoli_perm _ _ _ _ _ _)) (fun x => rfl) (fun x => rfl)

theorem dc_bool_viol (s0 s1 s2 a b c : Bool) :
    (false ^^ (false ^^ (s0 ^^ a) && (s1 ^^ b)) && (s2 ^^ c)) =
      (decide (a = !s0) && decide (b = !s1) && decide (c = !s2)) := by
  revert s0 s1 s2 a b c; decide

/-- `R` writes the violation event into the flag: on a state whose sign qubits hold `s` and whose
`anc`/`flag` are `0`, the flag of `R`'s output is the "all three literals false" event of the copies. -/
theorem dc_Rfun_flag (u g : ℕ) (o : Fin (v + w)) (jg : Basis (u + g))
    (z : Basis (v + w + (v + w) + (v + w))) (s : Basis 3) :
    dc_Rfun u g o (Fin.append (Fin.append (Fin.append jg z) s) (fun _ => false)) (dc_flag u g v w) =
      det_violEvent o s z := by
  have n01 := dc_s_ne_s u g (v := v) (w := w) (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := dc_s_ne_s u g (v := v) (w := w) (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := dc_s_ne_s u g (v := v) (w := w) (show (1 : Fin 3) ≠ 2 by decide)
  simp only [dc_Rfun, Function.update_self, Function.update_of_ne (dc_anc_ne_flag u g).symm,
    Function.update_of_ne (dc_s_ne_flag u g _).symm, Function.update_of_ne (dc_s_ne_anc u g _).symm,
    Function.update_of_ne (dc_s_ne_anc u g _), Function.update_of_ne n01, Function.update_of_ne n02,
    Function.update_of_ne n12, Function.update_of_ne n01.symm, Function.update_of_ne n02.symm,
    Function.update_of_ne n12.symm, Function.update_of_ne (dc_c1_ne_s u g o _),
    Function.update_of_ne (dc_c2_ne_s u g o _)]
  simp only [dc_c0, dc_c1, dc_c2, dc_s, dc_anc, dc_flag, Fin.append_left, Fin.append_right,
    det_violEvent, leftPart, rightPart]
  exact dc_bool_viol _ _ _ _ _ _

/-- The encoder's input `|j, 0^g, 0^K, 0^3⟩` on `u + g + K + 3` qubits. -/
def dc_encIn (u g : ℕ) (j : Basis u) : Basis (u + g + (v + w + (v + w) + (v + w)) + 3) :=
  Fin.append (det_fullIn (v := v) (w := w) u g j) (fun _ => false)

/-- The encoder's output `|j, gar j, var j 0, 0^w, var j 1, 0^w, var j 2, 0^w, sgn j 0, sgn j 1, sgn j 2⟩`. -/
def dc_encOut (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool)
    (gar : Basis u → Basis g) (j : Basis u) : Basis (u + g + (v + w + (v + w) + (v + w)) + 3) :=
  Fin.append (Fin.append (Fin.append j (gar j)) (det_in3 w (var j))) (sgn j)

/-- **THE ENCODER SPECIFICATION** (the only hypothesis left on the detector; to be discharged by a
reversible-encoder construction).  `Enc` is a circuit on `u + g + K + 3` qubits, `K = 3(v + w)`,
register layout (left-associated `Fin.append`s, qubit indices in order):
* `[0, u)`                    — clause index `j` (input, must be returned unchanged);
* `[u, u + g)`                — garbage, input `0^g`, output `gar j` (arbitrary);
* `[u + g, u + g + K)`        — three blocks of `v + w` qubits; block `t` gets `var j t` on its
                                 first `v` qubits and `0^w` on its last `w` (= `det_in3 w (var j)`);
* `[u + g + K, u + g + K + 3)` — the three sign bits `sgn j 0, sgn j 1, sgn j 2`.
All non-index inputs are `0`.  The requirement: on every basis input `|j, 0, 0, 0⟩` the circuit
outputs exactly the basis state `|j, gar j, var j 0 0^w, var j 1 0^w, var j 2 0^w, sgn j⟩`
(as a column of `circuitOp`: a classical reversible computation with garbage).  Nothing is required
on other inputs. -/
def dc_EncSpec (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g) :
    Prop :=
  ∀ (j : Basis u) (y : Basis (u + g + (v + w + (v + w) + (v + w)) + 3)),
    circuitOp Enc y (dc_encIn u g j) = if y = dc_encOut var sgn gar j then 1 else 0

/-- **The detector circuit** on `u + g + K + 3 + 2` qubits: the encoder, the three copies of `W`
on their blocks, then the reversible AND step `R` (flag = `dc_flag`). -/
def dc_detector (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w)) :
    List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3 + 2)) :=
  liftUC 2 (Enc ++ liftUC 3 (det_shiftC (u + g) (det_par3 W W W))) ++ dc_R u g o

/-- The detector's input `|j, 0^g, 0^K, 0^3, 0, 0⟩`. -/
def dc_detIn (u g : ℕ) (j : Basis u) : Basis (u + g + (v + w + (v + w) + (v + w)) + 3 + 2) :=
  Fin.append (dc_encIn (v := v) (w := w) u g j) (fun _ => false)

/-- **The detector's acceptance probability is `p_D(j)`** — only the encoder spec is assumed
(`R` is built from gates; its basis action is proved). -/
theorem dc_detector_pacc (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : dc_EncSpec Enc var sgn gar) (j : Basis u) :
    pacc (dc_detector Enc W o) (dc_flag u g v w) (dc_detIn u g j) = det_pD W o var sgn j := by
  rw [dc_detector, dc_pacc_after_perm _ _ _ (dc_R_perm u g o), dc_detIn, dc_prob_lift,
    det_prob_after_basis _ _ _ _ (hEnc j), dc_encOut, dc_prob_lift, det_prob_shift,
    det_pD_eq_prob]
  simp only [dc_Rfun_flag]

/-- **`p_D(j)` as ONE exact amplitude, with no `R`/`π` hypotheses**:
`⟨detIn j, 1| C · CNOT_{flag→r} · C† |detIn j, 0⟩ = p_D(j)` for `C = dc_detector Enc W o`. -/
theorem dc_detector_amplitude (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : dc_EncSpec Enc var sgn gar) (j : Basis u) :
    amplitude (accCircuit (dc_detector Enc W o) (dc_flag u g v w)) (ext0 (dc_detIn u g j))
        (ext1 (dc_detIn u g j)) = (det_pD W o var sgn j : ℂ) := by
  rw [acceptance_eq_amplitude, dc_detector_pacc Enc W o var sgn gar hEnc]

/-! ### Gate counts of the detector -/

theorem dc_twoCount_shiftC {m : ℕ} (k : ℕ) (C : List (Gate m)) :
    twoCount (det_shiftC k C) = twoCount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [show det_shiftC k (g :: C) = det_shift k g :: det_shiftC k C from rfl, twoCount_cons,
      twoCount_cons, ih]
    cases g <;> rfl

theorem dc_hcount_shiftC {m : ℕ} (k : ℕ) (C : List (Gate m)) :
    hcount (det_shiftC k C) = hcount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [show det_shiftC k (g :: C) = det_shift k g :: det_shiftC k C from rfl, hcount_cons,
      hcount_cons, ih]
    cases g with
    | one g q => cases g <;> rfl
    | two g a b h => cases g <;> rfl

theorem dc_twoCount_par3 {a b c : ℕ} (C1 : List (Gate a)) (C2 : List (Gate b)) (C3 : List (Gate c)) :
    twoCount (det_par3 C1 C2 C3) = twoCount C1 + twoCount C2 + twoCount C3 := by
  simp only [det_par3, twoCount_append, twoCount_liftUC, dc_twoCount_shiftC]

theorem dc_hcount_par3 {a b c : ℕ} (C1 : List (Gate a)) (C2 : List (Gate b)) (C3 : List (Gate c)) :
    hcount (det_par3 C1 C2 C3) = hcount C1 + hcount C2 + hcount C3 := by
  simp only [det_par3, hcount_append, hcount_liftUC, dc_hcount_shiftC]

theorem dc_twoCount_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    twoCount (dc_toffoli a b c hab hac hbc) = 6 := rfl

theorem dc_hcount_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hcount (dc_toffoli a b c hab hac hbc) = 2 := by
  simp [dc_toffoli, dc_ccz, hcount, Gate.kappa]

theorem dc_twoCount_R (u g : ℕ) (o : Fin (v + w)) : twoCount (dc_R u g o) = 15 := by
  rw [dc_R, twoCount_append, twoCount_append, dc_twoCount_toffoli, dc_twoCount_toffoli]; rfl

theorem dc_hcount_R (u g : ℕ) (o : Fin (v + w)) : hcount (dc_R u g o) = 4 := by
  rw [dc_R, hcount_append, hcount_append, dc_hcount_toffoli, dc_hcount_toffoli]; rfl

/-- `twoCount detector = twoCount Enc + 3·twoCount W + 15`. -/
theorem dc_twoCount_detector (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w)) :
    twoCount (dc_detector Enc W o) = twoCount Enc + 3 * twoCount W + 15 := by
  rw [dc_detector, twoCount_append, twoCount_liftUC, twoCount_append, twoCount_liftUC,
    dc_twoCount_shiftC, dc_twoCount_par3, dc_twoCount_R]; ring

/-- `hcount detector = hcount Enc + 3·hcount W + 4`. -/
theorem dc_hcount_detector (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w)) :
    hcount (dc_detector Enc W o) = hcount Enc + 3 * hcount W + 4 := by
  rw [dc_detector, hcount_append, hcount_liftUC, hcount_append, hcount_liftUC,
    dc_hcount_shiftC, dc_hcount_par3, dc_hcount_R]; ring

end Detector

/-! ## 4. EPR glue: `Σ_j p_D(j)` is ONE amplitude of an explicit circuit -/

section Glue

/-- Relabel a circuit along `n = n'` (`Fin.cast`). -/
def dc_castC {n n' : ℕ} (h : n = n') (C : List (Gate n)) : List (Gate n') := h ▸ C

theorem dc_amplitude_castC {n n' : ℕ} (h : n = n') (C : List (Gate n)) (x y : Basis n') :
    amplitude (dc_castC h C) x y =
      amplitude C (fun i => x (Fin.cast h i)) (fun i => y (Fin.cast h i)) := by
  subst h; rfl

theorem dc_twoCount_castC {n n' : ℕ} (h : n = n') (C : List (Gate n)) :
    twoCount (dc_castC h C) = twoCount C := by
  subst h; rfl

theorem dc_hcount_castC {n n' : ℕ} (h : n = n') (C : List (Gate n)) :
    hcount (dc_castC h C) = hcount C := by
  subst h; rfl

theorem dc_append_val {a b : ℕ} (x : Basis a) (y : Basis b) (p : Fin (a + b)) :
    Fin.append x y p = if h : p.val < a then x ⟨p.val, h⟩ else y ⟨p.val - a, by omega⟩ := by
  induction p using Fin.addCases with
  | left i => simp [Fin.append_left]
  | right i => simp [Fin.append_right]

theorem dc_snoc_val {k : ℕ} (x : Basis k) (b : Bool) (p : Fin (k + 1)) :
    (Fin.snoc x b : Basis (k + 1)) p = if h : p.val < k then x ⟨p.val, h⟩ else b := by
  induction p using Fin.lastCases with
  | last => simp
  | cast i => simp

variable {u g v w : ℕ}

/-- The "other" register of the EPR identity: everything but the clause index,
`m = g + K + 3 + 2 + 1` (garbage, copies, signs, ancilla, flag, readout). -/
abbrev dc_m (g v w : ℕ) : ℕ := g + (v + w + (v + w) + (v + w)) + 3 + 2 + 1

theorem dc_reg_eq (u g v w : ℕ) :
    u + g + (v + w + (v + w) + (v + w)) + 3 + 2 + 1 = u + dc_m g v w := by
  simp only [dc_m]; omega

/-- `s = 0^m`: the input of the "other" register. -/
def dc_sIn (g v w : ℕ) : Basis (dc_m g v w) := fun _ => false

/-- `t = 0^{m-1} 1`: the output of the "other" register (only the readout qubit is `1`). -/
def dc_tOut (g v w : ℕ) : Basis (dc_m g v w) := Fin.snoc (fun _ => false) true

/-- **The big circuit**: the EPR sandwich `Prep ++ lift(E) ++ Prep†` around
`E = accCircuit (dc_detector Enc W o) flag` (relabelled so the clause index is the first `u`
qubits — it already is; the relabelling only re-associates `Fin` sums). -/
def dc_bigCircuit (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w)) : List (Gate (u + dc_m g v w + u)) :=
  eprCircuit (dc_castC (dc_reg_eq u g v w) (accCircuit (dc_detector Enc W o) (dc_flag u g v w)))

theorem dc_in_eq (j : Basis u) :
    (fun i => Fin.append j (dc_sIn g v w) (Fin.cast (dc_reg_eq u g v w) i)) =
      ext0 (dc_detIn (v := v) (w := w) u g j) := by
  funext i
  simp only [dc_append_val, Fin.coe_cast, ext0, dc_snoc_val, dc_detIn, dc_encIn, det_fullIn, dc_sIn]
  split_ifs <;> first | rfl | omega

theorem dc_out_eq (j : Basis u) :
    (fun i => Fin.append j (dc_tOut g v w) (Fin.cast (dc_reg_eq u g v w) i)) =
      ext1 (dc_detIn (v := v) (w := w) u g j) := by
  funext i
  simp only [dc_append_val, Fin.coe_cast, ext1, dc_snoc_val, dc_detIn, dc_encIn, det_fullIn, dc_tOut]
  split_ifs <;> first | rfl | omega

/-- **HEADLINE: `Σ_j p_D(j) = 2^u · ⟨0^u, 0^m, 0^u | bigCircuit | ... ⟩`** — the single-amplitude
formula of `notes.md` §2, assuming only the encoder specification `dc_EncSpec`. -/
theorem dc_sum_pD_eq_amplitude (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : dc_EncSpec Enc var sgn gar) :
    ((∑ j : Basis u, det_pD W o var sgn j : ℝ) : ℂ) =
      (2 : ℂ) ^ u * amplitude (dc_bigCircuit Enc W o) (eprIn u (dc_m g v w) (dc_sIn g v w))
        (eprIn u (dc_m g v w) (dc_tOut g v w)) := by
  rw [dc_bigCircuit, ← epr_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dc_amplitude_castC, dc_in_eq, dc_out_eq, dc_detector_amplitude Enc W o var sgn gar hEnc]

/-- **Two-qubit-gate count of the big circuit**:
`twoCount ≤ 9·twoCount W + 3·twoCount Enc + 2u + 46`. -/
theorem dc_twoCount_bigCircuit (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w)) :
    twoCount (dc_bigCircuit Enc W o) ≤ 9 * twoCount W + 3 * twoCount Enc + 2 * u + 46 := by
  rw [dc_bigCircuit, twoCount_eprCircuit, dc_twoCount_castC]
  have := twoCount_accCircuit_le (dc_detector Enc W o) (dc_flag u g v w)
  rw [dc_twoCount_detector] at this
  omega

/-- **`H`/`CH` count of the big circuit** (the `√2`-exponent):
`hcount = 6·hcount W + 2·hcount Enc + 2u + 8`. -/
theorem dc_hcount_bigCircuit (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w)) :
    hcount (dc_bigCircuit Enc W o) = 6 * hcount W + 2 * hcount Enc + 2 * u + 8 := by
  rw [dc_bigCircuit, hcount_eprCircuit, dc_hcount_castC, hcount_accCircuit, dc_hcount_detector]
  ring

/-- **`Σ_j p_D(j) = 0 ↔` the single amplitude vanishes.** -/
theorem dc_sum_pD_eq_zero_iff_amplitude (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : dc_EncSpec Enc var sgn gar) :
    ∑ j : Basis u, det_pD W o var sgn j = 0 ↔
      amplitude (dc_bigCircuit Enc W o) (eprIn u (dc_m g v w) (dc_sIn g v w))
        (eprIn u (dc_m g v w) (dc_tOut g v w)) = 0 := by
  have h := dc_sum_pD_eq_amplitude Enc W o var sgn gar hEnc
  have h2 : (2 : ℂ) ^ u ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · intro h0
    rw [h0, Complex.ofReal_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h2
  · intro h0
    rw [h0, mul_zero, Complex.ofReal_eq_zero] at h
    exact h

/-- **Soundness through the single amplitude** (ARBITRARY `W`): if the amplitude vanishes, the
assignment `a(i) = [p_W(i) = 1]` read off `W` satisfies every clause. -/
theorem dc_soundness_amplitude (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : dc_EncSpec Enc var sgn gar)
    (h0 : amplitude (dc_bigCircuit Enc W o) (eprIn u (dc_m g v w) (dc_sIn g v w))
        (eprIn u (dc_m g v w) (dc_tOut g v w)) = 0) :
    ∀ j, det_sat var sgn (det_assign W o) j :=
  det_sum_pD_eq_zero_imp_sat W o var sgn
    ((dc_sum_pD_eq_zero_iff_amplitude Enc W o var sgn gar hEnc).2 h0)

/-- **Completeness through the single amplitude**: if `W` computes `a` exactly and `a` satisfies
every clause, the amplitude vanishes. -/
theorem dc_completeness_amplitude (Enc : List (Gate (u + g + (v + w + (v + w) + (v + w)) + 3)))
    (W : List (Gate (v + w))) (o : Fin (v + w))
    (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool) (gar : Basis u → Basis g)
    (hEnc : dc_EncSpec Enc var sgn gar) (a : Basis v → Bool)
    (hW : ∀ i, det_pW W o i = if a i then 1 else 0) (hsat : ∀ j, det_sat var sgn a j) :
    amplitude (dc_bigCircuit Enc W o) (eprIn u (dc_m g v w) (dc_sIn g v w))
        (eprIn u (dc_m g v w) (dc_tOut g v w)) = 0 :=
  (dc_sum_pD_eq_zero_iff_amplitude Enc W o var sgn gar hEnc).1
    (det_sat_imp_sum_pD_eq_zero W o var sgn a hW hsat)

end Glue

end EthFollowup.Quantum
