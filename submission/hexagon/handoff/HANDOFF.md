# Hexagon deposits: runbook for the agent doing the uploads

You will deposit papers on **Hexagon** (https://hexagonmath.org) for **Vaibhav Tulsyan**, in their own browser
session, signed in with their ORCID iD. This file is the authoritative plan. Each paper's folder also has an
`INSTRUCTIONS.md` with every form field written out; follow it for the form itself. Where this file and a folder's
`INSTRUCTIONS.md` disagree, this file wins. (Some folder files say "send Claude a screenshot" or point to
`../README.md`; ignore those and use the stop rules below.)

Prepared 7 Dec 2026; updated 16 Dec 2026 (live status re-checked that day against Hexagon's public API, see
"Already on Hexagon"; D3 package rebuilt on 16 Dec, still 10 pages).

---

## 0. Before anything else

1. Open `DECISIONS.md`. If its status line does not say `CONFIRMED`, **stop** and ask the person to review and
   confirm it. The declarations are the person's own attestations; never choose or change them yourself.
2. Make sure the person is signed in at https://hexagonmath.org (ORCID). **Never type, ask for or handle their
   ORCID password or any credential.** If signed out, ask them to sign in, then continue.
3. Open `DEPOSIT-LOG.md`. You record every action there (and tell the person what you recorded).

## 1. The queue

Hexagon allows **one new deposit per account per UTC day** (the day rolls over at 00:00 UTC). Do the next
undone item each day, in this order (as of 16 Dec 2026 none of D1–D7 or R1 is on Hexagon yet: the 14 Dec deposit
turned out to be D8, see below):

| Day | Folder | Upload this file | Preview must show | Kind |
|---|---|---|---|---|
| 1 | `D1-repnum` | `hexagon-repnum-note.zip` | 13 pages | new deposit ("Submit a work") |
| 2 | `D2-constellation` | `hexagon-constellation-note.zip` | 8 pages | new deposit |
| 3 | `D3-circuit` | `hexagon-circuit-note.zip` | 10 pages | new deposit |
| 4 | `D4-survey` | `hexagon-survey-note.zip` | 17 pages | new deposit |
| 5 | `D5-factoring` | `hexagon-factoring-note.zip` | 10 pages | new deposit |
| 6 | `D6-crossover` | `hexagon-crossover-note.zip` | 11 pages | new deposit |
| 7 | `D7-quantum-lb` | `hexagon-quantum-lb-note.zip` | 11 pages | new deposit |
| any | `R1-hc-revision` | `hexagon-hc-paper-v2.zip` | 30 pages | **revision** of existing record 2610.00672 |
| — | `D8-primes-ap` | — | — | **ALREADY DEPOSITED** on 14 Dec 2026 as 2612.01872 (see section 2); not in this package |

Titles, for the duplicate check (exact form titles are in each `INSTRUCTIONS.md`):

- D1: Representation numbers of quadratic forms and Tunnell's congruent-number test in time n^{o(1)}, assuming the new #SAT algorithms
- D2: Exact counting of prime constellations in time 2^{O(b/√log b)}, with a machine-checked twin-prime instance
- D3: A machine-checked proof of superlinear circuit lower bounds for E^NP, assuming the new #SAT algorithms
- D4: What survives the ETH refutations? A map of fine-grained hypotheses and conditional lower bounds
- D5: An independent machine-checked proof of deterministic factoring in time 2^{O(n/√log n)}, via the new #SAT algorithms
- D6: When do the new #SAT algorithms beat brute force? Crossover points of the proven bounds behind the ETH refutations
- D7: Clifford+T circuits for a language in E^NP need ε·ℓ√log ℓ two-qubit gates infinitely often, at zero or exponentially small error, assuming the new #SAT algorithms
- D8: Deterministic finding of the least prime in an arithmetic progression in time 2^{O(b/√log b)}

**D8 is already live.** The author deposited the least-prime note on 14 Dec 2026 (record **2612.01872**, published
2026-12-14 00:40 UTC); the live source carries a 13 Dec revision (Fouvry citation in the primitive-root remark). Do not
deposit it again. Its headline still rests on the author's own uniformity lemma (`lem:uniform`), which has had no
second reader; if that lemma needs a fix, the route is a *revision* of 2612.01872, not a new deposit.

**The revision (R1)** is not a new deposit. Whether it uses the daily slot is undocumented. Do it on Day 1 *after*
D1 is submitted. If the site refuses it because of the daily limit, try again on the next day, after that day's
new deposit.

## 2. Already on Hexagon: never deposit these

Checked 16 Dec 2026 with `https://hexagonmath.org/api/query?search_query=au:Tulsyan` (7 records):

- 2610.00672 — Hamiltonian cycles (v1). R1 is its revision.
- 2611.00088 — Eulerian circuits.
- 2611.00090 — Quantum circuit amplitudes.
- 2611.00115 — Class numbers (**already at v2**; its live source is byte-identical to the prepared v2 package, so
  there is nothing left to do for it).
- 2611.00116 — Parity of π(x).
- 2611.00149 — Barriers for the counting engines.
- 2612.01872 — Least prime in an arithmetic progression (deposited 14 Dec 2026; this was the "D8" package).

None of these folders is included in this package on purpose.

## 3. Procedure for a new deposit (D1–D7)

1. **Duplicate check.** Open `https://hexagonmath.org/api/query?search_query=au:Tulsyan&max_results=50` and the
   person's account page (https://hexagonmath.org/account). If this paper's title already appears there, published,
   in moderation or as a draft, **do not deposit**. Record it and move to the next item (it may resume an existing
   draft rather than create a second one, see step 3).
2. Go to https://hexagonmath.org and click **Submit a work**.
3. If the site offers to resume an existing draft of *this same paper*, resume it. Never resume a draft of a
   different paper.
4. **Upload** the zip named in the table. When asked for the main file, choose `main.tex`. Each zip holds exactly
   one file, `main.tex`. Do not unpack, edit or re-zip anything.
5. **Compile preview.** Wait for it. It must succeed and show the page count in the table. Previews have their own
   daily cap and do not use the deposit slot.
6. **Form fields**: copy them exactly from the folder's `INSTRUCTIONS.md` (title, abstract from `abstract.txt`,
   primary subject, cross-lists, MSC2020 codes, tags, tools; leave Formalizations and arXiv id empty).
   **Contributors**: the person only. AI systems go under Tools, never as contributors or authors.
7. **Declarations**: exactly as in `DECISIONS.md`. If human understanding is `some`, paste the folder's
   `provenance.txt` verbatim as the provenance statement.
8. Before the final submit, show the person a summary (title, page count, subject, declarations) if they are
   present. Then click **Submit** (or the equivalent "commit" step that reserves the identifier).
9. Record in `DEPOSIT-LOG.md`: date/time (UTC), folder, the identifier Hexagon assigned (e.g. `2612.0xxxx`), status
   shown (e.g. "in moderation"). Moderation usually takes about 48 hours on weekdays.

## 4. Procedure for the revision (R1)

Follow `R1-hc-revision/INSTRUCTIONS.md`. In short: open record **2610.00672** from the account page, choose
**Submit revised version** / **Revise** (NOT "Submit a work"), upload `hexagon-hc-paper-v2.zip`, main file
`main.tex`, preview must show 30 pages, keep every metadata field as in v1, paste the revision note given there,
same declarations as v1 (see `DECISIONS.md`), submit. Its `abstract.txt` is v1's abstract for reference only. It
is longer than the 1920-character limit for new deposits, so **do not re-paste it**; leave the abstract field as
the form pre-fills it.
If no revise option exists for that record, do NOT create a new work; record it and tell the person (the fallback
is emailing admin@hexagonmath.org).

## 5. Stop rules: stop, record, and tell the person, without improvising

- `DECISIONS.md` is not `CONFIRMED`, or the form asks a declaration not covered there.
- The compile preview fails, or shows a different page count.
- The upload is rejected (e.g. "file type not accepted").
- The daily limit is hit (then wait for the next UTC day).
- A duplicate (published, in moderation, or draft) is found.
- The site asks for anything unexpected: payment, a new kind of attestation, identity verification, or contact
  details beyond what is already on the account.
- Anything would require editing a paper, an abstract or a provenance statement.

## 6. Never

- Never edit, recompile or re-zip a paper. Upload the zip as given.
- Never deposit the papers listed in section 2, and never use "Submit a work" for R1.
- Never handle the person's credentials.
- Never list an AI as an author or contributor.
- Never change a declaration from `DECISIONS.md`.
- Never post about the deposits anywhere else.
