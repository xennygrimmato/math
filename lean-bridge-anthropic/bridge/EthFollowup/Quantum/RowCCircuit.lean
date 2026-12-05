/-
# Quantum row C — the circuit layer, assembled

Composes the verified pieces of the quantum row-C lower bound
(`research/quantum-lb/notes.md`) at the level of circuits and amplitudes:

* `ReversibleEncoder` — any classical straight-line circuit `c` whose wires carry the clause
  variables `var j t` and signs `sgn j t` compiles to an encoder satisfying `dc_EncSpec`;
* `DetectorCircuit` — three disjoint copies of a guessed witness circuit `W`, the AND step,
  the acceptance reflection and the EPR sum turn `Σ_j p_D(j)` into ONE amplitude;
* `Detector` — soundness for an arbitrary `W`.

Result: for every classical encoder circuit `c` and every guessed circuit `W`,
`Σ_j p_D(j) = 2^u · ⟨out| B |in⟩` for an explicit circuit `B`, and `⟨out| B |in⟩ = 0`
forces the assignment `i ↦ [p_W(i) = 1]` to satisfy every clause.

Still outside this file: a concrete classical circuit `c` for the JMV clause map (here the
hypotheses `hpos`, `hspos`), the time-budget assembly with `amplitude_TM_rate'` (arithmetic is in
`QLBArith`), and the Žák diagonalisation wrapper. `sorry`-free, no new axioms.
-/
import EthFollowup.Quantum.ReversibleEncoder

namespace EthFollowup.Quantum

/-- **The clause-violation sum is one amplitude** (encoder hypothesis discharged by the compiler). -/
theorem rowC_sum_eq_amplitude {u g v w : ℕ} (c : rev_BCirc u g) (W : List (Gate (v + w)))
    (o : Fin (v + w)) (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool)
    (pos : Fin 3 → Fin v → Fin (u + g)) (spos : Fin 3 → Fin (u + g))
    (hpos : ∀ j t i, rev_eval c j (pos t i) = var j t i)
    (hspos : ∀ j t, rev_eval c j (spos t) = sgn j t) :
    ((∑ j : Basis u, det_pD W o var sgn j : ℝ) : ℂ) =
      (2 : ℂ) ^ u * amplitude (dc_bigCircuit (rev_dcEnc w c pos spos) W o)
        (eprIn u (dc_m g v w) (dc_sIn g v w)) (eprIn u (dc_m g v w) (dc_tOut g v w)) :=
  dc_sum_pD_eq_amplitude _ W o var sgn _ (rev_dc_EncSpec c var sgn pos spos hpos hspos)

/-- **Soundness through one amplitude**: if the single amplitude vanishes, the assignment
`i ↦ [p_W(i) = 1]` satisfies every clause — for an ARBITRARY guessed circuit `W`. -/
theorem rowC_soundness {u g v w : ℕ} (c : rev_BCirc u g) (W : List (Gate (v + w)))
    (o : Fin (v + w)) (var : Basis u → Fin 3 → Basis v) (sgn : Basis u → Fin 3 → Bool)
    (pos : Fin 3 → Fin v → Fin (u + g)) (spos : Fin 3 → Fin (u + g))
    (hpos : ∀ j t i, rev_eval c j (pos t i) = var j t i)
    (hspos : ∀ j t, rev_eval c j (spos t) = sgn j t)
    (h0 : amplitude (dc_bigCircuit (rev_dcEnc w c pos spos) W o)
        (eprIn u (dc_m g v w) (dc_sIn g v w)) (eprIn u (dc_m g v w) (dc_tOut g v w)) = 0) :
    ∀ j, det_sat var sgn (det_assign W o) j :=
  dc_soundness_amplitude _ W o var sgn _ (rev_dc_EncSpec c var sgn pos spos hpos hspos) h0

end EthFollowup.Quantum
