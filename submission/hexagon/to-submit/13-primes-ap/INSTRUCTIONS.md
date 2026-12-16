> **Already deposited** on 14 Dec 2026 as Hexagon record 2612.01872 (published 2026-12-14 00:40 UTC). Do not upload again; any correction goes in as a revision of that record. The zip and preview below were rebuilt on 16 Dec from the live source (`../../deposited/2612.01872v1/main.tex`).

# Hexagon submission 13 (D8): least prime in an arithmetic progression

> **HOLD — do not deposit yet.** This paper's headline rests on a uniformity step that is **ours and
> unreviewed** (see below and `HANDOFF.md`). Everything in this folder is built and ready, but the author
> should get the uniformity lemma checked by a human before this is deposited. The rest of the queue
> (D1–D7, R1) does not depend on it.

Files in this folder: `hexagon-primes-ap-note.zip` (upload this), `abstract.txt` (paste), `provenance.txt`
(paste if you choose "some"), `preview.pdf` (what the compiled paper should look like, 7 pages).

> New content: running a bisection on Ni's progression count locates the least prime congruent to a mod q in
> time q^{o(1)}, unconditional on GRH. Proved ON PAPER ONLY; not formalised except for one elementary
> Mathlib lemma (the monotone-count fact the bisection uses).

## Why this is on hold

Ni's Corollary 10.5 counts primes in a residue class only for a **fixed** modulus q (his machine and
constant may depend on q). For fixed q the least prime is a constant, so the result needs a count that is
**uniform in q**. The paper obtains it as its own Lemma `lem:uniform`, by applying Ni's general
Theorem 10.4 to an input word encoding (x,q,a). **Ni does not state this uniform count**; it is the paper's
one non-routine step, and it has had no second reader. If that lemma is wrong or needs a hypothesis Ni's
theorem does not give, the headline time bound changes. Deposit only after this is checked.

## Steps (once cleared to deposit)

1. Go to https://hexagonmath.org and sign in with your ORCID iD.
2. Click **Submit a work**. One new deposit per UTC day; see `../README.md` and `HANDOFF.md` for the queue.
3. **Upload** `hexagon-primes-ap-note.zip`. Main file: `main.tex`.
4. **Preview**: wait for the compile. It should show **7 pages**.
5. Fill in the form fields below.
6. **Contributors**: yourself only. AI systems go under tools.
7. **Declarations**: see below.
8. **Submit**. Moderation usually takes about 48 hours on weekdays.

## Form fields

**Title**

```
Deterministic finding of the least prime in an arithmetic progression in time $2^{O(b/\sqrt{\log b})}$
```

**Abstract** — paste the full contents of `abstract.txt` (1895 characters, under the 1920 limit).

**Primary subject:** `math.NT`

**Cross-lists:** `cs.CC`, `cs.LO`

**MSC2020** (five, as in the paper's `\subjclass`):

- `11N13` — Primes in congruence classes
- `11Y16` — Number-theoretic algorithms; complexity
- `11A41` — Primes
- `68Q25` — Analysis of algorithms and problem complexity
- `11N05` — Distribution of primes

**Tags:**

- least prime in an arithmetic progression
- Linnik's theorem
- deterministic prime finding
- prime counting
- exact counting
- Exponential Time Hypothesis
- #SAT
- primitive roots

**Tools used:**

- Claude (Anthropic), via Claude Code
- Lean 4 with Mathlib
- TeX Live
- Python (numerical checks; not part of any proof)

**Formalizations:** leave empty (GitHub is not an allowlisted host; the repository and commit are cited in the paper).

**arXiv id:** leave empty.

## Declarations

- **Human understanding:** `all`, `some` or `none`. If `some`, paste `provenance.txt`.
- **Text origin:** "primarily AI-generated" (drafted by Claude in sessions you directed).
- **Four confirmations** (correctness, community interest, good-faith citations, rights): see below.
- **Licence:** CC BY 4.0 (suggested).
- **Supplementary AI-use material:** optional; may be skipped.

## What the paper claims (so your declarations match)

- **Proved on paper only, not formalised:** the least prime congruent to a mod q is computed
  deterministically in time q^{o(1)} (Theorem 1.1), conditional on Anthropic's #SAT engine and on Ni's
  general Theorem 10.4 (both unrefereed), via the paper's own uniform-count Lemma `lem:uniform`.
- **Machine-checked** (research/primes-next/LeastPrimeAP.lean; Mathlib only; sorry-free; axioms ⊆
  {propext, Classical.choice, Quot.sound}): only the elementary fact that the count of solutions up to a
  threshold is monotone and positive exactly at the least solution. Nothing else about Theorem 1.1 is formalised.
- **Ours, not Ni's:** the uniform-in-q count (`lem:uniform`). Ni's Corollary 10.5 is fixed-q only. Stated
  as such in the abstract, the intro and §2.
- **Negative half (on paper):** the counting route gives no primitive root in p^{o(1)} (a prime factor of
  p-1 of size Θ(p) forces a non-constant-size description); the least quadratic non-residue does reduce
  (degree two). Unconditionally, factoring p-1 does not close the gap and Burgess's p^{1/4+ε} stands.
- **Conditional corollary (on paper, doubly conditional; Corollary 4.2, added 13 Dec 2026):** under GRH for
  Dirichlet L-functions (claimed by OpenAI on 11-12 Dec 2026 with a Lean development we have NOT built) and
  the engine, the least primitive root is found deterministically in 2^{O(b/√log b)} = p^{o(1)}: factor p-1
  by iterating our minFac machine, then search g = 1,2,... with the classical test, whose length is
  (log p)^{O(1)} by Shoup's 1992 GRH bound. Composition of three known results; stated as such.
- **Machine-checked, Mathlib only** (research/primes-next/PrimitiveRootTest.lean; sorry-free; same axioms):
  the primitive-root test (orderOf g = p-1 iff g^((p-1)/q) ≠ 1 for all primes q | p-1) and the existence
  and minimality of the least primitive root. No running time, no GRH, no factoring is formalised.
- **Not claimed:** anything about the distribution or infinitude of primes in progressions; any case of
  GRH; any improvement to Linnik's constant (the proof uses Linnik's theorem). Constants astronomical.

## Package checks done

- Single `main.tex`, bibliography inlined, no `anc/`, no code, no long tables.
- Compiles from a fresh unzip in an empty directory with `pdflatex -interaction=nonstopmode -halt-on-error`
  (3 passes): 0 errors, no undefined references or citations, 7 pages (one 1.2pt overfull vbox at a page break).
- ZIP built with `zip -X -D -j`, containing only `main.tex`.
- No generative-model version names anywhere in the artifacts.
- GitHub repository cited with commit `5a57a87` (`5a57a87f52951f6aa6f8f655d1aca78372821f14`).
- Prior-art and citation check (7 Dec 2026; primitive-root literature re-checked 13 Dec 2026): web search found no q^{o(1)} deterministic algorithm for the
  least prime in a progression; Xylouris L=5.18 and the Bach-Sorenson GRH bound confirmed bibliographically.
