# Hexagon submission 12: quantum row-C lower-bound note

Files in this folder: `hexagon-quantum-lb-note.zip` (upload this), `abstract.txt` (paste), `provenance.txt` (paste if you choose "some"), `preview.pdf` (what the compiled paper should look like, 11 pages).

> New content: Williams' algorithmic method with a guessed quantum witness circuit and an exact-amplitude verifier gives, conditional on the claimed ETH refutations, a superlinear (ε·ℓ√log ℓ) two-qubit-gate lower bound against Clifford+T circuits for a classical language in E^NP, at zero or 2^{-δℓ} error, infinitely often, for circuits of description length ≤ 2^{ℓ^0.8}. Proved on paper; its circuit layer is machine-checked in Lean modulo the imported JMV local reduction. Companion: a simulation ceiling for deciding acceptance. NOT a BQP/classical separation; no bounded error.

## Before uploading

Nothing to do for the upload itself. The paper cites the repository at commit `7efc7b2`
(`7efc7b208ddbd9a562e8405590d0c05c01e01dea`), the HEAD when this package was built, which contains all the
Lean modules the paper names (`lean/EthFollowup/Quantum/`, mirrored in
`lean-bridge-anthropic/bridge/EthFollowup/Quantum/`) and the research notes (`research/quantum-lb/notes.md`,
`research/quantum-lb/sim-ceiling.md`). The note's own source (`quantum-lb-note/`) and this folder are
not yet committed; commit them before or after uploading (the paper does not claim that its source is at
`7efc7b2`).

It cites our published quantum note hexagon:2611.00090 and says exactly what is new relative to it
(§1.4 of the paper). It cites the classical row-C note (`02-circuit`, not yet deposited) as a preprint
with source in `circuit-note/`; if `02-circuit` gets a Hexagon id first, you may want to update that
bibitem (`TulC26`) to the id and rebuild the zip.

## Steps

1. Go to https://hexagonmath.org and sign in with your ORCID iD.
2. Click **Submit a work**. New accounts may deposit once per UTC day; check the queue in `../README.md`.
3. **Upload** `hexagon-quantum-lb-note.zip`. When asked for the main file, choose `main.tex`.
4. **Preview**: wait for the compile preview. It should show **11 pages**. If it reports an error, send Claude a screenshot.
5. Fill in the form fields below, in order.
6. **Contributors**: yourself only. AI systems are listed under tools, not as contributors.
7. **Declarations** (your decisions; see the section below).
8. **Submit**. Moderation usually takes about 48 hours on weekdays.

## Form fields

**Title**

```
Clifford+T circuits for a language in $\mathrm{E}^{\mathrm{NP}}$ need $\varepsilon\,\ell\sqrt{\log\ell}$ two-qubit gates infinitely often, at zero or exponentially small error, assuming the new #SAT algorithms
```

**Abstract** — paste the full contents of `abstract.txt` (1883 characters, under the 1920 limit).

**Primary subject:** `cs.CC`

**Cross-lists:** `quant-ph`, `cs.LO`

**MSC2020** (five, as in the paper's `\subjclass`):

- `68Q17` — Computational difficulty of problems (lower bounds, completeness, difficulty of approximation, etc.)
- `68Q12` — Quantum algorithms and complexity in the theory of computing
- `81P68` — Quantum computation
- `68Q15` — Complexity classes (hierarchies, relations among complexity classes, etc.)
- `03B35` — Mechanization of proofs and logical operations

**Tags** (12, limit 12):

- quantum circuit lower bounds
- Clifford+T
- two-qubit gates
- algorithmic method
- E^NP
- Exponential Time Hypothesis
- #SAT
- exact amplitudes
- strong simulation
- circuit lower bounds
- Lean 4
- formal verification

**Tools used:**

- Claude (Anthropic), via Claude Code
- Lean 4 with Mathlib
- TeX Live
- Python (numerical checks in the review pass; not part of any proof)

**Formalizations:** leave empty (GitHub is not an allowlisted host; the repository and commit are cited in the paper).

**arXiv id:** leave empty.

## Declarations

- **Human understanding:** `all`, `some` or `none`. If `some`, paste `provenance.txt` (no placeholders; read its account of what was reviewed and what was not).
- **Text origin:** "primarily AI-generated" (drafted by Claude in sessions you directed).
- **Four confirmations** (correctness, community interest, good-faith citations, rights): see what is claimed below.
- **Licence:** CC BY 4.0 (suggested).
- **Supplementary AI-use material:** optional; may be skipped.

## What the paper claims (so your declarations match)

- **Proved on paper only** (Theorems 1.2 and 1.3), conditional on (H_A) of hexagon:2611.00090 (three
  internal results of Anthropic's claimed #SAT manuscript), Žák's hierarchy theorem and the JMV local
  reduction: there are ε > 0 and a classical L₀ ∈ E^NP (the row-C language of `circuit-note/`) such that for
  infinitely many ℓ no Clifford+T circuit with ≤ ε·ℓ√log ℓ two-qubit gates and description length ≤ 2^{ℓ^0.8}
  computes L₀ on {0,1}^ℓ with zero error; and for every δ ∈ (0,1] the same with ε = ε(δ) at error ≤ 2^{-δℓ}.
  The Turing-machine wrapper, the use of Žák and the Williams assembly are NOT formalised.
- **Machine-checked** (namespace `EthFollowup.Quantum`, sorry-free, axioms ⊆ {propext, Classical.choice,
  Quot.sound}): `acceptance_eq_amplitude`, `twoCount_accCircuit_le`, `epr_sum`, the detector
  (`det_soundness`, `det_completeness'`, `dc_sum_pD_eq_amplitude`, `dc_soundness_amplitude`), the exact
  Toffoli and reversible compiler (`dc_toffoli_perm`, `rev_compile_spec`), and the time-budget arithmetic
  (`rate_exponent_le`, `side_condition`, `total_bound_le`, `small_error_copies`).
- **Machine-checked modulo an imported hypothesis:** `rowC_fromJMV`, `rowC_fromJMV_soundness`,
  `rowC_fromJMV_twoCount` (twoCount ≤ 9·twoCount W + 18·(o·2^(d+2)) + (9(v+w)+2u+55)) take `JMVData`, the
  output of the imported JMV local reduction; `sc_ceiling_core` and relatives take `sc_AmpSpec`, the
  amplitude equation (first conjunct) of the verified `amplitude_TM_rate'` of hexagon:2611.00090.
- **Stated plainly in the paper:** the machine-checked gate count has a 9w term (w = ancillas of the guessed
  circuit); the sharper count the time budget needs is on paper (Remark 3.5). The ceiling needs the
  input-length condition log(|C'|+2) ≤ (twoCount C'+2)^0.9 and is NOT a 2^{O(G/√log G)} bound for every
  circuit; its δ-form (poly-size acceptance in EXP) restates a known unconditional fact and is labelled a
  sanity check. The ceiling is mathematically close to hexagon:2611.00090's Corollary 1.3 (marginals).
- **Build provenance (stated in §7 and Limitations):** modules compiled with Lean 4.36.0 and a ported
  Mathlib, not under the repository's pinned v4.34.1; no fresh `leanchecker` replay; the bridge project was
  not built.
- **Not claimed:** any separation of BQP (or any quantum class) from a classical class; bounded (constant)
  error; gate-set independence; almost-everywhere bounds; any upper bound; any numerical value of ε. Everything
  is conditional on the claimed refutations, still under review.
- **Closest related work (cited and distinguished):** arXiv:2611.41566 (Meichanetzidis et al.; simulation
  upper bounds, not a lower bound — note this is an arXiv id, not a Hexagon id); arXiv:2611.01884 (Ben
  Daniel; space simulation and a lower bound against bounded-error quantum *machines* with linear advice at
  the same n√log n rate — a different, uniform model); hexagon:2611.01287 (Gheorghiu–Gupte; sampling).

## Package checks done

- Single `main.tex`, bibliography inlined (`thebibliography`), no `anc/`, no code, no `longtable`.
- Compiles from a fresh unzip in an empty directory with `pdflatex -interaction=nonstopmode -halt-on-error`
  (2 passes, and also 3): 0 errors, no undefined references or citations, no overfull boxes, 11 pages.
- ZIP built with `zip -X -D -j`, containing only `main.tex`.
- No generative-model version names anywhere in the artifacts.
- GitHub repository https://github.com/xennygrimmato/eth-hamiltonicity cited with commit `7efc7b2`
  (`7efc7b208ddbd9a562e8405590d0c05c01e01dea`), which contains the Lean sources and research notes; no
  placeholders.
- Novelty check (7 Dec 2026): Hexagon catalogue via its arXiv-compatible query API (quantum, quantum AND
  circuit, Clifford, Williams, "circuit lower bound", "algorithmic method", "lower bound", full cs.CC and
  quant-ph listings), arXiv API and web search. No algorithmic-method lower bound against quantum-circuit
  gate counts found.
