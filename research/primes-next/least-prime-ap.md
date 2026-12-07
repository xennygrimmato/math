# Least prime in an arithmetic progression in time q^{o(1)} (on paper)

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


Date 7 Dec 2026. All claims **conditional** on the engine (Hexagon 2610.00577) and on J. Ni, Hexagon
2612.00123, exactly as in the constellation note; unconditional otherwise (in particular on GRH/RH).
Tags: **[V: X]** verbatim from result X; **[P]** proved here; **[Cl]** classical, cited.

Throughout `q≥2`, `a` with `gcd(a,q)=1`, `b(x)=⌊log₂x⌋+1`, `T_C(b)=⌊C·2^{Cb/√log₂(b+2)}⌋=2^{O(b/√log b)}`.
`ℓ(q,a)` denotes the least prime `p≡a (mod q)`; it exists (Dirichlet).

## 1. The ingredients

**(E) The engine.** [V: Imported Thm, constellation note §2] A counting package with `U=O(n)` shared bits
and `gP=O(n)` is evaluated in `T_C(n)` steps; packages come from constant-size level-0 arithmetic
descriptions, `c₀=2²²c_S`.

**(N1) Progression count.** [V: Ni Cor 10.5] For input `(x,q,a)` encoded in one word of length `O(b(x))`
(Lemma 9 packing, `notes.md §4`), there is a machine computing
`π(x;q,a) = #{p ≤ x : p prime, p ≡ a (mod q)}` exactly in `T_C(b(x))`.
*Why it is a prime pattern.* The pattern has base variable `n` and one slot, with constraints
`2 ≤ n ≤ x`, `n = a + q·m` (one linear chain; `q,a` constants read from the input), `m ≥ 0`, and the single
prime indicator `1_P(n)`. This is Ni's single-kernel description plus one chain, so `c_S` rises by `O(1)`
and `U=O(b(x))`. Ni states exactly this object (he writes `π(N;q,a)` and its weighted sum `Σ_{p≡a} p`).

**(N2) Counting as a stepped program for FIND.** [V: Ni Thm 2.10 / Cor 1.1] Ni's prime-finder for "a prime
in `(N,2N]`" runs his counting machine as a subroutine inside a `b`-step bisection, with the interval
endpoints carried in the query word (Ni Thm 2.8 + Cor 2.9: polynomially many non-adaptive queries, linear
padding). The same subroutine mechanism applies to `π(·;q,a)` with no change: the only difference from Ni's
use is the extra chain `n=a+q·m` inside the fixed package, which does not touch the finding wrapper.

**(L) Linnik's theorem.** [Cl] There is an absolute constant `L` with `ℓ(q,a) ≤ q^L` for all `q` and all
`a` coprime to `q`. The best effective value is `L=5` (Xylouris 2011, improving Heath-Brown's `5.5`).
We use only that *some* fixed polynomial bound `q^L` holds.

## 2. The reduction

### 2.1 Reindexing (a pure-mathematics lemma) [P]

**Lemma 1.** For `0 ≤ a < q`, `gcd(a,q)=1`, the map `m ↦ a+q·m` is a bijection from
`{m ∈ ℕ : 2 ≤ a+q·m ≤ x, a+q·m prime}` to `{p ≤ x : p prime, p ≡ a (mod q)}`. Hence
`π(x;q,a) = #{m ∈ ℕ : 2 ≤ a+q·m ≤ x ∧ a+q·m prime}`.

*Proof.* `a+q·m ≡ a (mod q)`, and every `p≡a (mod q)` with `0≤a<q` is uniquely `a+q·m`, `m=(p−a)/q ∈ ℕ`
since `p≥a` for `p` on the progression and `0≤a<q≤p` (the sole prime `< q` on the class is `p=a` only if `a`
is prime, giving `m=0`). The map is injective (fixed `q`) and surjective onto the stated set. ∎

This is the identity that makes the congruence a **single chain**: `π(x;q,a)` counts the primes among the
values of one affine function of a contiguous variable `m`, so (N1) applies. (Verified exhaustively for all
coprime `(a,q)`, `q<40`, `x∈{50,200,1000}`: `check.py §A1`, 0 mismatches; e.g. `π(1000;7,3)=30`.)

### 2.2 The monotone count oracle and FIND [P from (N1),(N2),(E)]

Fix `(q,a)`. Define `F(x)=π(x;q,a)`. `F` is non-decreasing in `x`, `F(0)=0`, and `F(x)≥1 ⟺ x≥ℓ(q,a)`.
The least `x` with `F(x)≥1` is therefore exactly `ℓ(q,a)`, and it is prime (the witness `p≤x` realising
`F(x)=1` at `x=ℓ(q,a)` is `ℓ(q,a)` itself).

**Algorithm.** On input `(q,a)` with `gcd(a,q)=1`:
1. **Expand.** For `j=1,2,…` compute `F(2^j)` by (N1) until `F(2^j)≥1`. Let `J` be the first such `j`; then
   `2^{J-1} < ℓ(q,a) ≤ 2^J`.
2. **Bisect.** Binary-search `x∈(2^{J-1},2^J]` for the least `x` with `F(x)≥1`, each test one call of (N1).
   Return that `x`.

**Proposition 2 (correctness) [P].** The algorithm outputs `ℓ(q,a)`.
*Proof.* `F` is monotone with `F(ℓ(q,a))=1` and `F(ℓ(q,a)−1)=0`, so step 1 halts at the first `J` with
`2^J ≥ ℓ(q,a)`, and the bisection in step 2 returns the least `x` with `F(x)≥1`, which is `ℓ(q,a)`. ∎

(Emulated with the exact count oracle for all coprime `(a,q)`, `q<80`: `check.py §A2`, 0 mismatches.)

### 2.3 The time bound [P from (L)]

**Theorem 3 (least prime in a progression) [P; conditional on (E),(N1),(N2)].** There are a deterministic
Turing machine `M` and a constant `C` such that for every `q≥2` and every `a` with `gcd(a,q)=1`, `M` on
input `(q,a)` halts within `T_C(b(q))` steps and outputs `ℓ(q,a)`, the least prime `≡ a (mod q)`. In
particular `ℓ(q,a)` is computable deterministically in `q^{o(1)}`, **unconditionally on GRH**.

*Proof.* Correctness is Proposition 2. For the time: by (L), `ℓ(q,a) ≤ q^L`, so `J ≤ ⌈L·b(q)⌉+1` and every
`x` queried satisfies `b(x) ≤ L·b(q)+O(1) = O(b(q))`. Steps 1–2 make `O(J)=O(b(q))` calls to (N1), each of
cost `T_C(b(x)) = T_{C'}(b(q))` by (E),(N2) (the exponent `b/√log b` is monotone, and `L` is absorbed into
the constant). The arithmetic outside the engine (forming `2^j`, the chain constants, the bisection
bookkeeping) is `poly(b(q))`. A product of `O(b(q))` calls each `2^{O(b(q)/√log b(q))}` is
`2^{O(b(q)/√log b(q))}`. Since `b(q)=Θ(log q)`, this is `q^{o(1)}`. ∎

Note the a-priori bound (L) enters **only** the time estimate, not correctness: the expanding search halts
at `2^J ≈ ℓ(q,a)` whatever `ℓ(q,a)` is, so the running time is intrinsically `ℓ(q,a)^{o(1)}·poly(b(q))`, and
Linnik converts this to a bound uniform in `q`.

## 3. Variants and corollaries [P / sketch]

- **Least prime in `[a (mod q)] ∩ (y, z]`.** Replace `F(x)` by `π(z;q,a)−π(y;q,a)` with `y` carried in the
  query word (Lemma 9). Finds the least prime `>y` in the class; `y=0` is Theorem 3.
- **`k`-th prime in the class.** Bisect for the least `x` with `F(x)≥k`; cost `T_C(b(x))` with
  `x ≤ (k+o(1))·φ(q)^{-1}q log q` by Brun–Titchmarsh-type upper bounds, so `(kq)^{o(1)}` for `k=q^{O(1)}`.
- **Least prime with several congruences** `p≡aᵢ (mod qᵢ)` (CRT to one class mod `lcm(qᵢ)`): Theorem 3 with
  `q=lcm`.
- **Chebyshev/least over a Chebotarev-type pattern:** any prime pattern whose least solution has an a-priori
  polynomial bound `G(input)` yields a FIND result in `G^{o(1)}` by the same argument. Linnik supplies `G`
  for progressions; Bertrand/PNT supplies it for Ni's own "least prime `>N`" (= least prime in the trivial
  class). For `n²+1` and other Landau patterns there is **no** such bound (infinitude open), so FIND there
  only locates within a *promised* range (survey item 5).

## 4. Prior art and novelty (searched 7 Dec 2026)

- **Deterministic cost before the engines.** Enumerate the Linnik range: test `a, a+q, …` for primality
  (AKS, poly each) up to `ℓ(q,a) ≤ q^L`, cost `q^{L+o(1)}` with `L=5` (Xylouris). Under GRH,
  `ℓ(q,a) ≤ (φ(q)log q)² = q^{2+o(1)}`, so GRH-conditional cost `q^{2+o(1)}`. No sublinear-in-`ℓ(q,a)`
  deterministic method is known (the problem is to *find*, not to *bound*).
- **Web search** ("deterministic least prime in arithmetic progression subexponential", "least prime AP
  algorithm complexity"): returns only size bounds (Linnik, Xylouris `L=5`; Friedlander–Iwaniec; Fiori's
  conjecture `ℓ(q,a) ≤ 3φ(q)log q·log φ(q)`) and their *use* in algorithms (Harvey–van der Hoeven's integer
  multiplication, Lipton–Vishnoi's PIT), **not** an algorithm computing `ℓ(q,a)` with a proven sublinear
  bound. Nothing `q^{o(1)}`.
- **Hexagon** (`/api/v1/works?q=least prime arithmetic progression`): empty. The engine-based
  number-theory corpus (2610.00600 factoring, 2611.00115 class numbers, 2611.00116 parity, 2611.00149
  barrier, 2612.00123 Ni) is enumerated in `notes.md §7`; none finds the least prime in a progression.
- **Ni** states `π(N;q,a)` (Cor 10.5) and "a prime in `(N,2N]`" (Cor 1.1) but **not** the least prime in a
  progression; it is an unstated corollary of his two results. **The result is new** relative to Ni, to the
  classical literature, and to this repository.

**Honest strength.** A famous problem (Linnik's constant); jump from `q^{2+o(1)}` (GRH) / `q^{5+o(1)}`
(unconditional) to `q^{o(1)}` unconditional on GRH. **Honest weakness.** Conditional on two unrefereed
developments; galactic constants; exponential space; `π(·;q,a)` rests on Ni's Cor 10.5, whose Lean proof
is not in his public release (same caveat as the constellation note's paper theorem; only the plain twin
count is machine-checked anywhere). This note is not formalised.

## 5. Numerics (this folder, `check.py §A`, output `check.out`)

- `§A1`: `π(x;q,a)` by direct prime-filter vs the single-chain reindexing agree for all coprime `(a,q)`,
  `q<40`, `x∈{50,200,1000}` — 0 mismatches.
- `§A2`: the bisection on the exact count oracle returns the least prime `≡a (mod q)` for every coprime
  `(a,q)`, `q<80` — 0 mismatches. Largest realised exponent `log ℓ(q,a)/log q = 1.83` (at `q=5,a=4,ℓ=19`);
  all `≤ q^{1.83}`, comfortably inside Linnik's `q^5`.
- `§A3`: sample "large" least primes, e.g. `ℓ(907,1)=5443` (`log_907 = 1.26`).
