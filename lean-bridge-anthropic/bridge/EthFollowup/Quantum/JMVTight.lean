/-
# Row C without the ancilla term: a `w`-free two-qubit-gate count

`JMVEncoder.rowC_fromJMV_twoCount` bounds the big row-C circuit by
`9·twoCount W + 18·(o·2^(d+2)) + (9(v + w) + 2u + 55)`.  The `9w` part is an artefact of the
compiler count `rev_compile_twoCount : twoCount (rev_compile c outs) ≤ 6s + o`, which charges one
CNOT to each of the `o` output slots, although a slot with `outs r = none` compiles to the
`const false` gate and so emits no gate at all.

This file (new; no existing file is changed) proves:

1. `jt_compile_twoCount` — the sharper compiler count
   `twoCount (rev_compile c outs) ≤ 6s + jt_nOut outs`, where `jt_nOut outs` is the number of
   output slots `r` with `outs r ≠ none` (`jt_nOut_le` : `jt_nOut outs ≤ o`, so this refines the old
   bound).
2. `jt_nOut_dcOuts` — for the `dc_EncSpec` layout, exactly `3v + 3` slots are `some` (the `3v`
   index bits and the `3` sign bits; the `3w` ancilla slots are `none`), independently of `w`;
   hence `jt_dc_twoCount : twoCount (rev_dcEnc w c pos spos) ≤ 6g + (3v + 3)`.
3. `rowC_fromJMV_twoCount'` — the tightened capstone
   `twoCount (big circuit) ≤ 9·twoCount W + 18·(o·2^(d+2)) + (9v + 2u + 55)`.

**Where `w` entered.**  `dc_twoCount_bigCircuit` is `≤ 9·twoCount W + 3·twoCount Enc + 2u + 46`; its
non-encoder terms do not mention `w`: the three copies of `W` (`3·twoCount W`) and the reflection
`dc_R` (`15`) form the detector (`dc_twoCount_detector`, an equality), `accCircuit` triples that and
adds one gate (`twoCount_accCircuit_le`), and the EPR sandwich adds `2u` (`twoCount_eprCircuit`).
So the encoder's output block was the only source of `w` in the gate count; with (2) it is gone.
(The register width `u + dc_m g v w + u` still contains the `3w` ancilla qubits of the three copies
of `W`; that is a qubit count, not a gate count.)

`sorry`-free, no new axioms; new names carry the prefix `jt_` (plus the primed capstone).
-/
import EthFollowup.Quantum.JMVEncoder

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

open Finset

/-! ## 1. The sharper compiler count -/

/-- The number of output slots that actually copy a wire (`outs r ≠ none`). -/
def jt_nOut {α : Type*} {o : ℕ} (outs : Fin o → Option α) : ℕ :=
  (Finset.univ.filter fun r => outs r ≠ none).card

theorem jt_nOut_eq_sum {α : Type*} {o : ℕ} (outs : Fin o → Option α) :
    jt_nOut outs = ∑ r, if outs r ≠ none then 1 else 0 := by
  rw [jt_nOut, Finset.card_filter]

/-- `jt_nOut` never exceeds the number of slots (so `jt_compile_twoCount` refines
`rev_compile_twoCount`). -/
theorem jt_nOut_le {α : Type*} {o : ℕ} (outs : Fin o → Option α) : jt_nOut outs ≤ o := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin o)) (fun r => outs r ≠ none)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- An output gate costs one CNOT if it copies a wire, nothing if it is `none`. -/
theorem jt_outGate_twoCount {m m' : ℕ} (h : m ≤ m') (ow : Option (Fin m)) {N : ℕ}
    (e : Fin m' → Fin N) (t : Fin N) :
    twoCount (rev_gateC e t (rev_outGate h ow)) ≤ if ow ≠ none then 1 else 0 := by
  cases ow with
  | none => simp [rev_outGate, rev_gateC, twoCount]
  | some w =>
    exact (rev_cnot_twoCount _ _).trans (by simp)

theorem jt_addOut_twoCount {k s : ℕ} (c : rev_BCirc k s) {N : ℕ} :
    ∀ {o : ℕ} (outs : Fin o → Option (Fin (k + s))) (e : Fin (k + (s + o)) → Fin N),
      twoCount (rev_gates (rev_addOut c outs) e) ≤
        6 * s + ∑ r : Fin o, (if outs r ≠ none then 1 else 0)
  | 0, outs, e => (rev_gates_twoCount c e).trans (Nat.le_add_right _ _)
  | o + 1, outs, e => by
    have ih := jt_addOut_twoCount c (fun r => outs (Fin.castSucc r))
      (fun w => e (Fin.castSucc (n := k + (s + o)) w))
    simp only [rev_addOut, rev_gates]
    rw [twoCount_append, Fin.sum_univ_castSucc]
    have := jt_outGate_twoCount (m' := k + (s + o)) (by omega) (outs (Fin.last o))
      (fun w => e (Fin.castSucc (n := k + (s + o)) w)) (e (Fin.last (k + (s + o))))
    omega

/-- **Sharper compiler count**: at most `6` two-qubit gates per classical gate plus one CNOT per
output slot that copies a wire (`outs r ≠ none`); `none` slots cost nothing. -/
theorem jt_compile_twoCount {k s o : ℕ} (c : rev_BCirc k s) (outs : Fin o → Option (Fin (k + s))) :
    twoCount (rev_compile c outs) ≤ 6 * s + jt_nOut outs := by
  rw [jt_nOut_eq_sum]
  exact jt_addOut_twoCount c outs (rev_reg k s o)

/-! ## 2. The `dc_EncSpec` output map has exactly `3v + 3` copying slots -/

theorem jt_nOut_append {α : Type*} {a b : ℕ} (A : Fin a → Option α) (B : Fin b → Option α) :
    jt_nOut (Fin.append A B) = jt_nOut A + jt_nOut B := by
  rw [jt_nOut_eq_sum, jt_nOut_eq_sum, jt_nOut_eq_sum, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem jt_nOut_blk {m v : ℕ} (w : ℕ) (p : Fin v → Fin m) : jt_nOut (rev_blk w p) = v := by
  rw [rev_blk, jt_nOut_append, jt_nOut_eq_sum, jt_nOut_eq_sum]
  simp

/-- **The copying slots of the `dc_EncSpec` encoder number exactly `3v + 3`, for every `w`**: the
`3v` index bits of the three witness blocks and the `3` sign bits; the `3w` ancilla slots are
`none`. -/
theorem jt_nOut_dcOuts {m v : ℕ} (w : ℕ) (pos : Fin 3 → Fin v → Fin m) (spos : Fin 3 → Fin m) :
    jt_nOut (rev_dcOuts w pos spos) = 3 * v + 3 := by
  rw [rev_dcOuts, jt_nOut_append, rev_detOuts, jt_nOut_append, jt_nOut_append, jt_nOut_blk,
    jt_nOut_blk, jt_nOut_blk, jt_nOut_eq_sum]
  simp
  ring

/-- **`w`-free encoder count**: `twoCount (rev_dcEnc w c pos spos) ≤ 6g + (3v + 3)` (compare
`rev_dc_counts`: `≤ 6g + (3(v + w) + 3)`). -/
theorem jt_dc_twoCount {u g v : ℕ} (w : ℕ) (c : rev_BCirc u g) (pos : Fin 3 → Fin v → Fin (u + g))
    (spos : Fin 3 → Fin (u + g)) :
    twoCount (rev_dcEnc w c pos spos) ≤ 6 * g + (3 * v + 3) := by
  have h := jt_compile_twoCount (o := v + w + (v + w) + (v + w) + 3) c (rev_dcOuts w pos spos)
  rw [jt_nOut_dcOuts] at h
  exact h

/-! ## 3. The tightened capstone -/

/-- **Big row-C circuit from `RowCCircuit`, `w`-free count**: for any classical encoder circuit `c`
with `g` gates, `twoCount ≤ 9·twoCount W + 18g + (9v + 2u + 55)`. -/
theorem jt_rowC_twoCount {u g v w : ℕ} (c : rev_BCirc u g) (W : List (Gate (v + w)))
    (oq : Fin (v + w)) (pos : Fin 3 → Fin v → Fin (u + g)) (spos : Fin 3 → Fin (u + g)) :
    twoCount (dc_bigCircuit (rev_dcEnc w c pos spos) W oq) ≤
      9 * twoCount W + 18 * g + (9 * v + 2 * u + 55) := by
  have hbig := dc_twoCount_bigCircuit (rev_dcEnc w c pos spos) W oq
  have henc := jt_dc_twoCount w c pos spos
  omega

/-- **Explicit two-qubit-gate count of the big circuit built from `JMVData`, with no dependence on
the ancilla width `w` of the guessed circuit `W`**:
`≤ 9·twoCount W + 18·(o·2^(d+2)) + (9v + 2u + 55)`.  (Replaces the `9(v + w)` of
`rowC_fromJMV_twoCount` by `9v`.) -/
theorem rowC_fromJMV_twoCount' {u v o d w : ℕ} (J : JMVData u v o d) (W : List (Gate (v + w)))
    (oq : Fin (v + w)) :
    twoCount (dc_bigCircuit (rev_dcEnc w J.circ J.pos J.spos) W oq) ≤
      9 * twoCount W + 18 * (o * 2 ^ (d + 2)) + (9 * v + 2 * u + 55) := by
  have h := jt_rowC_twoCount J.circ W oq J.pos J.spos
  have hg := J.size_le
  omega

end EthFollowup.Quantum
