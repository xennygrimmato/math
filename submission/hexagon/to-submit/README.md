# Hexagon submission queue: use `../handoff/`

**Updated 7 Dec 2026 (late).** The authoritative deposit plan is now `../handoff/HANDOFF.md`, packaged as
`../handoff/zips/hexagon-handoff-ALL.zip` (one zip per paper also in `../handoff/zips/`). The earlier master package
`hexagon-submit-all.zip` was removed: it still listed the class-number v2 as a pending deposit, but that version is
already live.

## Live on Hexagon (checked 16 Dec 2026 against `https://hexagonmath.org/api/query?search_query=au:Tulsyan`)
- 2610.00672 — Hamiltonian cycles (v1). Folder `07-hc-revision` is its pending **revision**.
- 2611.00088 — Eulerian circuits.
- 2611.00090 — Quantum circuit amplitudes.
- 2611.00115 — Class numbers, **at v2**. The live source is byte-identical to `01-classnumber-v2`, so both
  `01-classnumber` folders are done.
- 2611.00116 — Parity of π(x) (`03-parity`, done).
- 2611.00149 — Barriers (`09-barrier`, done).
- 2612.01872 — Least prime in a progression (`13-primes-ap`, deposited by the author 14 Dec 2026; folder now holds the live text).

## Still to deposit (one per UTC day), as in `../handoff/HANDOFF.md`
1. `10-repnum` (13 pp) · 2. `11-constellation` (8 pp) · 3. `02-circuit` (10 pp) · 4. `04-survey` (17 pp) ·
5. `05-factoring` (10 pp) · 6. `06-crossover` (11 pp) · 7. `12-quantum-lb` (11 pp) · plus the `07-hc-revision`
revision (30 pp) on any day.

**`13-primes-ap` is live** (2612.01872). Its uniformity lemma (`lem:uniform`) is still unreviewed; a fix would be a revision.

Every upload zip holds only `main.tex` and was recompiled from a fresh unzip on 7 Dec 2026 (D3 and 13-primes-ap again on 16 Dec 2026): 0 errors, no undefined
references, page counts as listed.

## Not in the queue
- **MC222** (`research/mm/paper-mc222/hexagon/`): unconditional, uses `bv_decide` (365 auxiliary axioms), never
  deposited; needs `build_package.sh` run with the author's details.

Nothing here is auto-submitted.
