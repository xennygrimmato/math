# The fine-grained quantum simulation ceiling (strong-simulation upper bound)

> **Correction (7 Dec 2026, after review).** Two statements below are stronger than what is proved:
> 1. The theorem holds only when the input-length side condition `log₂(|code|+2) ≤ (twoCount C' + 2)^{9/10}`
>    holds. `QLBArith.side_condition` discharges it only in the row-C regime (G ≥ 2ℓ/a), not for every
>    circuit: a circuit with few two-qubit gates and very many one-qubit gates violates it. "Every Clifford+T
>    circuit" in §1 must be read with that condition; outside it only the trivial bound applies.
> 2. The δ-form (§2) adds nothing as a class statement: poly-size acceptance is in EXP unconditionally
>    (BQP ⊆ PP ⊆ PSPACE). It is a sanity check on the step bound, not a result.
> Also: `sc_ceiling_core` mentions no Turing machine; the machine-level statement is on paper (§4 already says
> the `Outputs`-level theorem is not compiled). The Lean lemmas and their axiom audit are unaffected.

Companion note to `notes.md`. Logarithms are base 2. `G = twoCount C` is the number of
two-qubit gates of a Clifford+T circuit `C`.

Qualifiers that belong in every statement of this result: **this is an UPPER bound (a classical
*strong-simulation* ceiling) on the complexity of deciding circuit *acceptance*; it is exact
(zero-error); it rests on the already-verified exact-amplitude machine `amplitude_TM_rate'`, and so
inherits that theorem's conditionality on the claimed 2026 ETH refutations; it is the simulation
companion of the row-C lower bound, NOT a new separation.**

---

## 1. The ceiling

**Theorem (ceiling).** There is a single deterministic Turing machine `M` and a constant `K` such
that for every Clifford+T circuit `C` on `n` qubits, flag qubit `f` and input `x`, `M` on the
encoding of the acceptance circuit `C' = accCircuit C f` outputs four integers `a : Fin 4 → ℤ` that
decide the (zero-error) acceptance of `C` on `x` by an **exact integer test**

* `p_acc(x) = 0  ⇔  a = 0`,
* `p_acc(x) = 1  ⇔  a₀ = 2^{hcount C} ∧ a₁ = a₂ = a₃ = 0`,

with `p_acc(x) = (Re Σ_j a_j ωʲ) / 2^{hcount C}`, and halts within

```
⌊ K · 2^{ K·(G+2) / √log₂(G+2) } ⌋   steps,   G = twoCount C,
```

i.e. in `2^{O(G/√log G)}` time, provided the input-length side condition
`log₂(|code|+2) ≤ (twoCount C' + 2)^{9/10}` holds (discharged for `C'` via
`QLBArith.side_condition`).

This is the fine-grained **simulation ceiling**: a classical machine strong-simulates the acceptance
of any `G`-two-qubit-gate Clifford+T circuit in `2^{O(G/√log G)}` steps.

### Why `O(G/√log G)` and not `O(G)`

The acceptance probability `p_acc(x) = Σ_{y: y_f = 1} |⟨y|C|x⟩|²` is realised as a *single* amplitude
of a circuit `C' = C · CNOT_{f→r} · C†` on one extra readout qubit
(`AcceptanceSemantic.acceptance_eq_amplitude`). That circuit has `twoCount C' ≤ 3G + 1`
(`AcceptanceStructural.twoCount_accCircuit_le`; `CS† = CS·CZ` is the only gate costing two) and
`hcount C' = 2·hcount C`. The amplitude machine `amplitude_TM_rate'` computes any amplitude exactly in
`⌊C·2^{C(G'+2)/√log₂(G'+2)}⌋` steps with `G' = twoCount C'`; passing from `G'` to a bound in `G`
preserves the `√log` denominator — `3G+1` only changes the leading constant (`K = 3C`). The `√log`
saving over the trivial `2^{O(G)}` enumeration is exactly the strength the amplitude machine buys.

## 2. The δ-form corollary: poly-size acceptance ∈ EXP

**Corollary (δ-form).** For every `δ > 0` there is a constant `D_δ` with
`K(G+2)/√log₂(G+2) ≤ δ·(G+2) + D_δ` for all `G ≥ 0` (because `√log₂(G+2) → ∞`), hence the step bound
is `≤ 2^{δ·G} · 2^{2δ+D_δ}`. Therefore for any family of Clifford+T circuits with `twoCount C =
poly(n)` the acceptance ceiling is `2^{o(twoCount C)} ≤ 2^{poly(n)}`: deciding acceptance of
poly-two-qubit-gate Clifford+T circuits is in classical **EXP** (the `BQP ⊆ EXP` direction, at the
granularity of two-qubit gates).

## 3. What rests on what

The amplitude machine `amplitude_TM_rate'` is an **already-verified theorem of this repository**
(row Q, `lean-bridge-anthropic/bridge/EthFollowup/Quantum/QRate.lean`): one Turing machine and one
constant returning the four Kronecker integers of every amplitude with the
`⌊C·2^{C(G+2)/√log₂(G+2)}⌋` step bound under the stated length condition. The ceiling here is a
corollary of it applied to the acceptance circuit `C'`.

Honest caveats:

* **Conditional.** Through `amplitude_TM_rate'` the ceiling inherits conditionality on the claimed
  2026 ETH refutations — it is not an unconditional simulation result.
* **Strong simulation of acceptance, exact.** We decide `p_acc ∈ {0,1}` exactly (zero error). We do
  not claim a bounded-error (BQP-style) simulation; the small-error trade-offs are those of `notes.md`
  §6.
* **Upper bound, not a separation.** This is the simulation/upper-bound companion of the row-C
  lower bound; it does not by itself separate complexity classes.
* **Relation to Quantinuum/MIT "hexagon" (arXiv 2611.41566).** That work gives #SAT-engine classical
  simulators that reproduce *amplitudes* only in the regime `G = o(n√log n)` two-qubit gates; the
  ceiling here is about deciding *acceptance* (a single real amplitude's `{0,1}` test) and holds for
  all `G`, at `2^{O(G/√log G)}` cost, via the exact-amplitude machine rather than a tensor-network /
  #SAT engine. The two are complementary: an amplitude-reproduction regime bound vs. an
  acceptance-decision time ceiling.

## 4. Machine-checked status

`lean/EthFollowup/Quantum/SimCeiling.lean` (mirrored in the bridge), `sorry`-free, axioms
`⊆ {propext, Classical.choice, Quot.sound}`:

* the exact integer acceptance test (`sc_omega_indep` — ℤ-linear independence of `{1,ω,ω²,ω³}`;
  `sc_pacc_zero_iff`, `sc_pacc_one_iff`, `sc_pacc_re`);
* the gate budget `(3G+1+2)/√log(3G+1+2) = O(G/√log G)` as a pure real inequality
  (`sc_gate_budget_le`, with `sc_twoCount_accCircuit_ge`);
* the `hAmp → time-bound` combinator (`sc_ceiling_core`), taking the amplitude-equation core of
  `amplitude_TM_rate'` as the hypothesis `sc_AmpSpec`;
* the δ-form (`sc_delta_exponent`, `sc_delta_step_bound`).

The amplitude-equation core `sc_AmpSpec` is a byte-for-byte subset of the bridge signature of
`amplitude_TM_rate'`; a full bridge build discharges it.

### The one-line bridge corollary

With the full `amplitude_TM_rate'` in scope, the `GraphProblems.Outputs`-level ceiling is one line:
`∃ M K, ∀ C f x`, provided the side condition on `|circCode (accCircuit C f) (ext0 x) (ext1 x)|`
(`QLBArith.side_condition`), `GraphProblems.Outputs M (circCode (accCircuit C f) (ext0 x) (ext1 x))
(outWord a (hcount (accCircuit C f)))` within `⌊K·2^{K(twoCount C+2)/√log₂(twoCount C+2)}⌋` steps,
the returned `a` deciding acceptance by `sc_pacc_zero_iff`/`sc_pacc_one_iff` and the step count being
the `Outputs` witness of `amplitude_TM_rate'` at `Cir = accCircuit C f`, floor-monotone-bounded by
`sc_gate_budget_le`. That statement needs the bridge objects `GraphProblems.Outputs`, `circCode`,
`outWord` and so is recorded (verbatim hypothesis) in the doc-comment on `sc_ceiling_core`, not
compiled in the stand-alone container.
