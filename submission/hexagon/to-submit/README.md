# Hexagon submission queue: use `../handoff/`

**Updated 7 Dec 2026 (late).** The authoritative deposit plan is now `../handoff/HANDOFF.md`, packaged as
`../handoff/zips/hexagon-handoff-ALL.zip` (one zip per paper also in `../handoff/zips/`). The earlier master package
`hexagon-submit-all.zip` was removed: it still listed the class-number v2 as a pending deposit, but that version is
already live.

## Live on Hexagon (checked 7 Dec 2026 against `https://hexagonmath.org/api/query?search_query=au:Tulsyan`)
- 2610.00672 — Hamiltonian cycles (v1). Folder `07-hc-revision` is its pending **revision**.
- 2611.00088 — Eulerian circuits.
- 2611.00090 — Quantum circuit amplitudes.
- 2611.00115 — Class numbers, **at v2**. The live source is byte-identical to `01-classnumber-v2`, so both
  `01-classnumber` folders are done.
- 2611.00116 — Parity of π(x) (`03-parity`, done).
- 2611.00149 — Barriers (`09-barrier`, done).

## Still to deposit (one per UTC day), as in `../handoff/HANDOFF.md`
1. `10-repnum` (13 pp) · 2. `11-constellation` (8 pp) · 3. `02-circuit` (10 pp) · 4. `04-survey` (17 pp) ·
5. `05-factoring` (10 pp) · 6. `06-crossover` (11 pp) · 7. `12-quantum-lb` (11 pp) · plus the `07-hc-revision`
revision (30 pp) on any day.

**On hold, not in the daily queue:** `13-primes-ap` (6 pp, least prime in a progression). It is built and
ready (zip, preview, abstract, provenance, INSTRUCTIONS), but its headline rests on a uniformity lemma that
is ours and unreviewed; deposit only after the author has it checked. See `../handoff/HANDOFF.md`.

Every upload zip holds only `main.tex` and was recompiled from a fresh unzip on 7 Dec 2026: 0 errors, no undefined
references, page counts as listed.

## Not in the queue
- **MC222** (`research/mm/paper-mc222/hexagon/`): unconditional, uses `bv_decide` (365 auxiliary axioms), never
  deposited; needs `build_package.sh` run with the author's details.

Nothing here is auto-submitted.
