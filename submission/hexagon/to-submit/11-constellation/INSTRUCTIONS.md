# Hexagon submission 11: prime-constellation note

Files in this folder: `hexagon-constellation-note.zip` (upload this), `abstract.txt` (paste), `provenance.txt` (paste if you choose "some"), `main.pdf` (what the compiled paper should look like, 8 pages).

> New content: the exact twin-prime count in time 2^{O(b/√log b)}, machine-checked in Lean 4 on J. Ni's prime-counting development; the general prime-constellation count and the Goldbach count r(N) are corollaries of the same method, on paper only. The method is Ni's; we claim no asymptotic, density or infinitude.

## Before uploading

Nothing to do for the upload itself. The paper cites the repository at commit `d1ed31a`
(`d1ed31abf9186002d2adb9dbf0e2461259bf053c`), the current HEAD, which contains the twin Lean development
(`research/next/lean-twins/`, built on Ni's release `v0.1-verified`) and the research notes
(`research/primes-constellations/`, `research/primes-rh/NI-2611.md`).

## Steps

1. Go to https://hexagonmath.org and sign in with your ORCID iD.
2. Click **Submit a work**. New accounts may deposit once per UTC day; check the queue in `../README.md`.
3. **Upload** `hexagon-constellation-note.zip`. When asked for the main file, choose `main.tex`.
4. **Preview**: wait for the compile preview. It should show **8 pages**. If it reports an error, send Claude a screenshot.
5. Fill in the form fields below, in order.
6. **Contributors**: yourself only. AI systems are listed under tools, not as contributors.
7. **Declarations** (your decisions; see the section below).
8. **Submit**. Moderation usually takes about 48 hours on weekdays.

## Form fields

**Title**

```
Exact counting of prime constellations in time $2^{O(b/\sqrt{\log b})}$, with a machine-checked twin-prime instance
```

**Abstract** — paste the full contents of `abstract.txt` (1730 characters, under the 1920 limit).

**Primary subject:** `math.NT`

**Cross-lists:** `cs.CC`, `cs.DS`

(`cs.LO` is also defensible for the formalisation angle and can be added if the form allows a third.)

**MSC2020** (five; checked as plausibly assignable against the MSC2020 scheme on 7 Dec 2026):

- `11N05` — Distribution of primes
- `11A41` — Primes
- `11Y11` — Primality
- `68Q25` — Analysis of algorithms and problem complexity
- `03B35` — Mechanization of proofs and logical operations

(The form allows five. `11P32` — Goldbach-type theorems; other additive questions involving primes — is also
valid and can replace `11A41` if you prefer to foreground the Goldbach corollary.)

**Tags** (11, limit 12):

- twin primes
- prime constellations
- admissible tuples
- Goldbach's problem
- prime-counting function
- Ramanujan sums
- exact counting
- #SAT
- Exponential Time Hypothesis
- Lean 4
- formal verification

**Tools used:**

- Claude (Anthropic), via Claude Code
- Lean 4 with Mathlib
- TeX Live
- Python (numerical checks)

**Formalizations:** leave empty (GitHub is not an allowlisted host; the repository and commit are cited in the paper).

**arXiv id:** leave empty.

## Declarations

- **Human understanding:** `all`, `some` or `none`. If `some`, paste `provenance.txt` (no placeholders; read its account of what was reviewed and what was not).
- **Text origin:** "primarily AI-generated" (drafted by Claude in sessions you directed).
- **Four confirmations** (correctness, community interest, good-faith citations, rights): see what is claimed below.
- **Licence:** CC BY 4.0 (suggested).
- **Supplementary AI-use material:** optional; may be skipped.

## What the paper claims (so your declarations match)

- Machine-checked in Lean (`TwinIndependent.twinPrimeCounting_time`, module `TwinIndependent.Solution`;
  statement `ExactTwinPrimeCounting` in `TwinIndependent.MainResults`; axioms propext, Classical.choice,
  Quot.sound only; no sorry, no axiom in the twin sources): a finite-alphabet Mathlib Turing machine outputs
  the exact number of twin primes p ≤ N (p and p+2 both prime) within ⌊C·2^{C·b/√log₂(b+2)}⌋ steps, b the bit
  length of N. Built on J. Ni's prime-counting development (release v0.1-verified) by a fibre product of his
  four-kernel descriptor with a shifted copy, linked by x_72 = x_0 + 2. This rests on Anthropic's Lean
  development of its claimed ETH refutation (under review) and on Ni's unrefereed development; the twin
  development was NOT rebuilt here and, unlike the project's main theorems, has had no fresh leanchecker
  replay in this session (stated plainly in the paper's Limitations and in provenance.txt).
- Proved on paper only, not formalised: the exact count of any fixed prime constellation {n+h₁,…,n+h_k} up
  to N, and the Goldbach count r(N) = #{(p,q) prime : p+q = N}, in time 2^{O(b/√log b)}, as corollaries of
  Ni's method (conditional on Ni's counting theorem — whose Lean proof is not in his public release — or his
  per-query theorems plus the fibre-product bookkeeping, and on the engine). Precision does not grow with k;
  only fixed k is covered.
- Checked numerically only (Python, Ni's kernel parameters; not part of any proof): π₂(N′) for all N′ ≤ 500
  (π₂(500) = 24), r(N′) for all 4 ≤ N′ ≤ 500 (r(300) = 42), gap counts at distance 2,4,6,8, and
  #{n ≤ 40 : n²+1 prime} = 12; the twin sanity values twinPrimeCount(5,100,1000) = 2,8,35.
- Not claimed: any asymptotic, density (Hardy–Littlewood) or infinitude statement; anything about Goldbach's
  conjecture for all N (verifying a whole range [4,X] is not accelerated); anything uniform in k; anything
  practical (constants astronomical, exponential space). The method is Ni's; our only contributions are the
  machine-checked twin instance and the on-paper extension.

## Package checks done

- Single `main.tex`, bibliography inlined (`thebibliography`), no `anc/`, no code, no `longtable`.
- Compiles from a fresh unzip with `pdflatex -interaction=nonstopmode -halt-on-error` (3 passes): 0 errors,
  no undefined references, 8 pages. One overfull hbox of 10.9pt (an unbreakable Lean identifier; invisible,
  left as is).
- ZIP built with `zip -X -D -j`, containing only `main.tex`.
- No generative-model version names anywhere in the artifacts.
- GitHub repository https://github.com/xennygrimmato/eth-hamiltonicity cited with commit `d1ed31a`
  (`d1ed31abf9186002d2adb9dbf0e2461259bf053c`), the current HEAD, which contains the twin Lean sources and the
  research notes; no placeholders.
