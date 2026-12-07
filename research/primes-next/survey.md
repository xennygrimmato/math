# primes-next: what else becomes solvable in N^{o(1)} from Ni's method, ranked

> **Correction (7 Dec 2026, after review against Ni's PDF, hexagonmath.org/pdf/2612.00123).**
> 1. Ni's Corollary 10.5(2) states `π(N;q,a)` only **"for fixed integers q ≥ 1 and a"**; its machine and
>    constant may depend on `q`. The uniform-in-`q` count that item 1 / (N1) needs is **not stated by Ni**.
>    It is our application of his general Theorem 10.4 (Def. 10.3) to an input `N=⟨x,q,a⟩` that encodes
>    the triple, with `q,a` constants of the description and the congruence written as one product `z·q`
>    and one chain `n = z·q + a` (a chain with coefficient `q` would break the coefficient bound 32). See
>    Lemma `lem:uniform` in `primes-next-note/main.tex`. Status: **on paper, ours**; not "Ni's own
>    stated corollary". Ni reports Lean statements for Thm 10.4 / Cor 10.5 in a development checkout
>    (his §9.7), which we have not read.
> 2. Prior art was overstated: enumerating `a, a+q, …` costs `ℓ(q,a)/q` primality tests, so
>    `q^{L−1+o(1)}` unconditionally and `q^{1+o(1)}` under GRH (GRH bound `(1+o(1))(φ(q)log q)²` is
>    Bach–Sorenson 1996, not Heath-Brown 1992). The published Xylouris constant is `L = 5.18`, not 5.
> 3. This does not "attack Linnik's constant": it uses Linnik's theorem and says nothing about `L`.
> 4. FIND needs only sequential runs of the counting machine (Ni's Cor 1.1 is "two runs of the machine");
>    Ni's Thm 2.10 is not needed. The `k`-th-prime variant needs a range bound that Brun–Titchmarsh (an
>    upper bound on counts) does not give.
> Text below is kept as first written; where it conflicts with this box, the box wins.


Date: 7 Dec 2026. Author of these notes: research session for V. Tulsyan.
Everything is **conditional** on (i) Anthropic's/OpenAI's claimed subexponential #SAT algorithms
(Hexagon 2610.00577, the "engine"), under review; and (ii) J. Ni, *Exact prime counting and
deterministic prime finding in time N^{o(1)}*, Hexagon 2612.00123v1 (read from TeX source via
`research/primes-rh/NI-2611.md` and `research/primes-constellations/notes.md`). Running time is always
`T_C(b) = ⌊C·2^{Cb/√log₂(b+2)}⌋ = 2^{O(b/√log b)}`, `b` the input bit length; for inputs of size N this is
`N^{o(1)}`.

Two primitives are reused throughout:

- **COUNT** (Ni / our constellation note). The exact count of a *prime pattern* — a sum, over the
  solutions of a **constant-size** level-0 arithmetic description (variables; products `x·y`; linear
  chains with coefficient mass ≤ 32/side; comparisons), of a product of a **fixed** number `k` of prime
  indicators `1_P(nᵢ)` times a monomial weight — is computable in `T_C`. Ramanujan's sum makes
  `μ(d)=Σ_{x∈Units(d)} e(x/d)` and `Λ=μ∗log` analytic factors, so the prime indicator
  `1_P(n)=−μ(n)Λ(n)/log n` becomes four certified rational-kernel factors; `k` indicators are a
  **fibre product** of `k` kernel copies over a shared base (constellation note, `notes.md §3`).
- **FIND** (Ni's own Thm 2.10 / Cor 1.1, used for "a prime in (N,2N]"). If a monotone COUNT oracle
  `F(x)=#{solutions ≤ x}` is a prime pattern and a solution is guaranteed to exist with value `≤ G`,
  then the **least** solution is found by expanding/bisecting search on `F`, in `log G` COUNT calls, i.e.
  `T_C(log G)·poly`. Ni instantiates FIND with `F=π`.

The decisive feasibility test for a new problem is therefore: **is its indicator/weight expressible with a
*constant* number of products, chains and comparisons?** Modular exponentiation `x^e mod p` with `e` of
`Θ(log p)` bits is **not** (it costs `Θ(log p)` products, pushing `U` to `Θ(b²)` and the time to
`2^{O(b²/√log b)} ≫ 2^b`). This single criterion separates the winners from the losers below.

## Ranked table (strength × rigor)

Strength = size of the complexity jump over the prior art and fame of the problem. Rigor: **paper+**
(rests on Ni's own *stated* corollary, firmest short of the machine-checked twin case); **paper**
(rests on Ni's general Thm 10.4 / our fibre-product bookkeeping, both on paper); **neg** (clean negative).

| # | problem | result | status | depends on | new? |
|---|---------|--------|--------|-----------|------|
| 1 | **Least prime `≡ a (mod q)`** (Linnik's problem) | found deterministically in `q^{o(1)}` | **paper** (uniformity in `q` is ours, see box) | COUNT = Ni Thm 10.4 applied to `⟨x,q,a⟩` + sequential bisection + Linnik | **yes** (not in Ni, not in repo) |
| 2 | primitive root mod `p` in `p^{o(1)}` | **does NOT reduce**; best stays `p^{1/4+ε}` (Burgess) + factoring `p-1` (now `p^{o(1)}`) | **neg**, proved | — (obstruction) + factoring note | negative is new/clean |
| 3 | Liouville `L(N)=Σ_{n≤N} λ(n)` exactly in `N^{o(1)}` | holds (λ via `Σ_{d²∣n} μ(n/d²)`, integer-valued) | **paper** | COUNT (one phase + one `d²` product) | small extension of Ni's Mertens |
| 4 | `k`-almost-primes / semiprimes `#{n≤N: Ω(n)=k}` | holds for fixed `k`, `N^{o(1)}` | **paper** | COUNT (`k` prime slots, one product chain `Πpᵢ=n`) | in our `notes.md §5(e)`, restated |
| 5 | least prime value of a fixed poly `f` (Landau-type, e.g. least `n` with `n²+1` prime) ≤ a given height | found in `(height)^{o(1)}` *if existence is given* | **paper** | COUNT (poly pattern) + FIND | corollary, no a-priori range |
| 6 | least quadratic non-residue mod `p` | already `p^{o(1)}` (our class-number note) **and** poly-time (OpenAI quasi-RH) | done elsewhere | class-number note; OAI003 | **not new** |
| 7 | Mertens `M(N)`, `π(x;q,a)`, `Σ_{p≤N} f(p)` | hold in `N^{o(1)}` | Ni's own | Ni Cor 10.5 | **Ni's**, not new |

Items 1–5 are the content below; 6–7 are recorded for completeness and explicitly disclaimed as not new.

## Verdicts, one paragraph each

**1. Least prime in an arithmetic progression — STRONGEST NEW RESULT.** `π(x;q,a)=#{p≤x: p prime,
p≡a (mod q)}` is Ni's **own** Corollary 10.5, so COUNT applies on his firmest footing; the congruence is a
single linear chain `p=a+q·m` (one extra variable, `c_S` up by `O(1)`). Expanding/bisecting search
(FIND, which Ni already runs for "a prime in (N,2N]") returns the least prime `ℓ(q,a)`. Linnik's theorem
`ℓ(q,a) ≤ q^L` (effective `L=5`, Xylouris) bounds the search range, so the time is
`ℓ(q,a)^{o(1)} = q^{o(1)}`, **unconditional on GRH**. Prior deterministic art: `q^{L+o(1)}` (enumerate the
Linnik range) or `q^{2+o(1)}` under GRH (least prime `≤ (φ(q)log q)²`); no sublinear-in-`ℓ` method exists
(web + Hexagon search: nothing). Full proof: `least-prime-ap.md`. Numerics: `check.py §A`.

**2. Primitive root mod `p` — DOES NOT WORK, and this is a clean negative.** `g` is a primitive root iff
for every prime `q∣p-1`, `g^{(p-1)/q} ≢ 1`, equivalently `g` is **not** a `q`-th power. For `q=2` this is
"`g` is a quadratic non-residue", a **degree-2** condition (`∃y: g≡y²`, one product) — which is exactly why
the least QNR *does* reduce (item 6). But a generic `p` has a **large** prime factor `q∣p-1` (e.g. a safe
prime `p=2q+1` has `q=(p-1)/2 ~ p/2`), and the `q`-th-power test `∃y: g≡y^q mod p` needs `y^q`, i.e.
`Θ(log q)=Θ(log p)` products — **not constant**. Encoding it makes `U=Θ(b²)` and the engine time
`2^{O(b²/√log b)} ≫ 2^b = p`, worse than trial division. Combining with our subexponential factoring does
**not** rescue it: factoring `p-1` is now `p^{o(1)}`, but that only makes *testing* one candidate cheap; the
*search* still costs `ℓ(p) = p^{1/4+ε}` candidates (Burgess, the best unconditional bound on the least
primitive root), and the engine cannot shortcut the search because the count of primitive roots `≤ X` is
not a constant-size pattern. **Net: no improvement over the classical `p^{1/4+ε}`.** Full discussion and
the numerically-verified identities: `primitive-roots.md`, `check.py §B`.

**3. Liouville `L(N)`.** Ni's Corollary 10.5 already lists Mertens `M(N)=Σμ(n)` (Ramanujan sum ⇒ one phase
factor, integer-valued — note this corrects our old `p3` claim that "Möbius on full factors is not an
engine primitive"). Liouville extends this: `λ(n)=Σ_{d²∣n} μ(n/d²)`, a descriptor with one extra product
`d·d` and one phase factor, integer-valued, so `L(N)` is a single admissible sum. Identity and values
verified (`check.py §D1`: `M(100)=1, M(500)=−6; L(100)=−2, L(500)=−20`). Status: paper; not machine-checked.

**4. `k`-almost-primes / semiprimes.** `#{n≤N: Ω(n)=k} = #{p₁≤…≤p_k prime: Πpᵢ≤N}` (unique factorisation
makes the ordered tuple a unique witness). `k` prime slots, one product chain, one comparison: COUNT gives
`N^{o(1)}` for fixed `k`; `k=2` is the semiprime count. Verified (`check.py §D2`: semiprimes ≤100 = 34,
3-almost ≤100 = 22). This is `notes.md §5(e)` restated; paper only.

**5. Landau-type finding.** `#{n≤X: f(n) prime}` is a prime pattern (poly in one variable), so the least
`n≤X` with `f(n)` prime is found by FIND in `X^{o(1)}` — **but** only given that one exists `≤ X` (no
Dirichlet/Linnik analogue for `n²+1`, `n²+1` infinitude being open). So this is a conditional "locate within
a promised range", weaker than item 1 which carries its own existence guarantee. Paper only.

**6. Least QNR.** Settled in our class-number note (`01-classnumber-v2`, `lqnr_TM_rate`, machine-checked) by
counting squares via `y²` and taking `NR(prefix)=r−z₀−(S−z₀)/2`, and also poly-time from OpenAI's quasi-RH
(entry 003, `n(p)≤C(log p)^A`). **Not new.** We record it only to contrast with item 2: QNR = the `q=2`
case that *does* reduce.

**7. Ni's own corollaries.** `Σ_{p≤N} f(p)` (his headline `S(N)=Σp`), `π(x;q,a)`, `M(N)`: all in his
Corollary 10.5. Not new; listed so the table is exhaustive over the brief's candidates.

## What the brief asked, point by point

- **π(N;q,a), how large can q be?** COUNT is exact for **every** `q<x`: the chain `p=a+qm` is constant-size
  regardless of `q`'s magnitude (the variable `m` ranges in `[0,(x−a)/q]`). So there is no restriction on
  `q` for the *count*. Ni's Cor 10.5 states it for fixed `q` only; the uniform form is ours (see box). (The interesting new use is the *finding* wrapper, item 1.)
- **Σ_{p≤N} f(p) for periodic/polynomial f (e.g. sum of primes).** Ni's own (weight `ω=f(n)` a monomial, or
  `f` periodic = a residue descriptor). Not new.
- **Semiprimes / k-almost-primes.** Item 4. Holds on paper, fixed `k`.
- **Mertens / Liouville.** Möbius **does** admit the kernel (Ramanujan sum); `M(N)` is Ni's, `L(N)` is the
  small new extension (item 3). The old "Möbius is not a primitive" claim is false (corrected in
  `NI-2611.md`).
- **Deterministic FINDING via COUNT + bisection:** least prime in a progression **works** (`q^{o(1)}`,
  item 1, the flagship); least QNR is already done/poly-time (item 6); **primitive root does NOT reduce**
  (item 2), and combining with factoring leaves it at the classical `p^{1/4+ε}`.

## Strongest honest result

**Item 1 — the least prime in the arithmetic progression `a (mod q)` is found deterministically in
`q^{o(1)}`**, conditional on the engine and on Ni's Corollary 10.5, **unconditional on GRH**. It is new, it
attacks a famous problem (Linnik's constant), and it rests on Ni's firmest stated corollary plus his own
finding machinery plus classical Linnik — the best strength×rigor on offer. It is written up on paper in
`least-prime-ap.md` and drafted as a short paper in `primes-next-note/main.tex`.

## Files

`survey.md` (this), `least-prime-ap.md`, `primitive-roots.md`, `check.py`, `check.out`,
`LeastPrimeAP.lean` (optional Mathlib-only lemma). Paper: `primes-next-note/main.tex`.
