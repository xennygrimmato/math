# Hexagon submission queue (as of 4 Nov 2026)

> **CORRECTION (2026-12-07):** this file (4 Nov) is stale. `03-parity` is ALREADY PUBLISHED (hexagon:2611.00116) and `09-barrier` is ALREADY PUBLISHED (hexagon:2611.00149) — do NOT resubmit them. Still-to-submit order: 01-classnumber-v2, 10-repnum, 02-circuit, 04-survey (add new citations first), 05-factoring, 06-crossover; 07-hc-revision is a Revise on 2610.00672. Confirm live status on your ORCID dashboard before each deposit. See `../SUBMISSION-GUIDE.md` and the master `../hexagon-submit-all.zip` → SUBMIT-ALL.md.


Each folder holds everything for one upload: the ZIP, `abstract.txt`, `provenance.txt`, a `preview.pdf` and
`INSTRUCTIONS.md` with every form field. Every ZIP was rebuilt from the current source and compiled from a fresh unzip
with `pdflatex -halt-on-error` (0 errors, no undefined references, no long tables, repository and commit cited, no
placeholders).

**Limit:** new accounts may deposit once per UTC day. Your account allowed more today; if the form refuses, wait for the
next UTC day (00:00 UTC = 4 pm Pacific).

## Already submitted
- hexagon:2610.00672 — Hamiltonian cycles (v1)
- hexagon:2611.00088 — Eulerian circuits note
- hexagon:2611.00090 — Quantum circuits note

## To submit, in this order

| # | Folder | Paper | Pages | Why this position |
|---|---|---|---|---|
| 1 | `01-classnumber` | Class numbers, square roots, non-residues | 11 | strongest number-theory result; can go today |
| 2 | `02-circuit` | Machine-checked E^NP circuit lower bound | 10 | can go today; modest (the bound is OpenAI's Cor. 1.4) |
| 3 | `03-parity` | Parity of π(x) in x^{o(1)} | 9 | strongest new result; first next day |
| 4 | `04-survey` | What survives the ETH refutations? | 14 | survey, priority credits fixed |
| 5 | `05-factoring` | Independent proof of factoring in 2^{O(n/√log n)} | 10 | second proof of a known result |
| 6 | `06-crossover` | Crossover points of the proven bounds | 11 | computations, not theorems |
| 7 | `07-hc-revision` | HC paper v2 (two added citations) | 30 | use **Revise** on 2610.00672, not a new submission |

If you have only one slot on a given day, go down the table in order.
