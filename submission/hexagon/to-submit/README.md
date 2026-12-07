# Hexagon submission queue (updated 7 Dec 2026)

This file and `SUBMIT-ALL.md` (at the root of the master `hexagon-submit-all.zip`) agree. The 4 Nov version of this
file was stale: it listed `03-parity` and `09-barrier` as "to submit", but both are already live.

Each folder holds everything for one upload: the ZIP, `abstract.txt`, `provenance.txt`, a preview PDF and
`INSTRUCTIONS.md` with every form field. Every ZIP was rebuilt from the current source and compiled from a fresh unzip
with `pdflatex -halt-on-error` (0 errors, no undefined references, no long tables, repository and commit cited, no
placeholders).

**Limit:** new accounts may deposit once per UTC day (00:00 UTC = 4 pm Pacific). A duplicate deposit wastes a day,
so check your ORCID dashboard before each one.

## Already published: do NOT resubmit
- hexagon:2610.00672 — Hamiltonian cycles (v1). Folder `07-hc-revision` is its **Revise**, not a new deposit.
- hexagon:2611.00088 — Eulerian circuits note
- hexagon:2611.00090 — Quantum circuits note
- hexagon:2611.00116 — Parity of π(x). Folder `03-parity` is kept for reference only; skip it.
- hexagon:2611.00149 — Three ½-exponent barriers. Folder `09-barrier` is kept for reference only; skip it.

## To submit, in this order (one per UTC day)

| # | Folder | Paper | Pages | Why this position |
|---|---|---|---|---|
| 1 | `01-classnumber-v2` | Class numbers, square roots, non-residues in \|D\|^{o(1)} | 12 | strongest number-theory result. Submit **v2** (it corrects v1's non-residue/sqrt claims); ignore `01-classnumber`. |
| 2 | `10-repnum` | Representation numbers / Tunnell in n^{o(1)} | 13 | machine-checked; strong number-theory result |
| 3 | `02-circuit` | Machine-checked E^NP circuit lower bound | 10 | modest (the bound is OpenAI's Cor. 1.4); our part is the Lean proof |
| 4 | `04-survey` | What survives the ETH refutations? | 17 | updated 7 Dec with three new Hexagon entrants (van der Zanden, Ni, Peng–Wu) |
| 5 | `05-factoring` | Independent proof of factoring in 2^{O(n/√log n)} | 10 | second proof of a known result; low priority |
| 6 | `06-crossover` | Crossover points of the proven bounds | 11 | computations, not theorems; low risk |
| 7 | `11-constellation` | Exact counting of prime constellations, with a machine-checked twin-prime instance | 8 | **new (7 Dec).** Consider moving it up: it is a new machine-checked result, stronger than #5 and #6. Builds on Ni (hexagon:2612.00123), which is live. |
| — | `07-hc-revision` | HC paper v2 (two added citations) | 30 | use **Revise** on 2610.00672, not a new deposit |

If you have only one slot on a given day, go down the table in order.

## Not in the numbered queue
- **MC222** (`research/mm/paper-mc222/hexagon/`): 2×2 over F₂ needs exactly 7 AND gates. Unconditional. It uses
  `bv_decide` (365 auxiliary axioms), so it is outside the standard-axiom policy; the paper says so. Run
  `research/mm/paper-mc222/hexagon/build_package.sh` with your author name and ORCID.

Nothing here is auto-submitted. ORCID sign-in is yours.
