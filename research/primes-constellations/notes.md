# H56: exact prime-correlation counts in time N^{o(1)} from Ni's reduction

Written for a referee. Date: 4 Dec 2026. Paper under discussion: J. Ni, *Exact prime counting and
deterministic prime finding in time N^{o(1)}*, Hexagon 2612.00123v1 (1 Dec 2026), read from the TeX source
(all ten sections). Numbering below is that of the Hexagon PDF: engine §2, formula §3, quadrature §4,
rounding §5, coefficients §6, network §7, machines §8, formal §9, general theorem §10.

Tags on every statement:

- **[P]** proved in this note (full proof given; "Lean" added where it is machine-checked here);
- **[V: X]** follows verbatim from the named result X of the paper, or from its proof where stated;
- **[C: X]** conditional on X;
- **[J]** conjecture / not provable by this method as far as I can see;
- **[F]** fails, with the place where it fails.

Throughout, b = b(N) is the bit length of N, T_C(N) = ⌊C·2^{C b/√log₂(b+2)}⌋, 1_P is the prime indicator,
Units(d) = {0 ≤ x < d : gcd(x,d) = 1} (so Units(1) = {0}), e(t) = exp(2πit).

---

## 0. Verdict

**H56 holds for (a), (b), (c), (d) and for most of (e), for every fixed pattern.** Three things the lead
should know before reading further.

1. **The premise of H56 is wrong in one respect.** Ni's general theorem (Theorem 10.4, with Definition 10.3)
   *does* cover prime correlations. Its hypotheses allow any constant-size arithmetic description and any
   constant number k of analytic factors; nothing restricts the summation to one index tuple (n; d, x, y).
   Two indicators are simply 8 factors over a description with the variables (n; d₁,x₁,y₁; d₂,x₂,y₂). So
   π₂(N), r(N), prime values of a fixed polynomial and fixed-gap counts are **unlisted corollaries of
   Theorem 10.4**, obtained by checking Definition 10.3 (Proposition 7 below). Ni's Corollary 10.5 lists
   only Σ f(p), primes in a progression and Mertens; neither the paper, nor its remarks, nor its repository
   mentions twin primes, Goldbach or constellations.
2. **This repository already contains the result.** `research/next/x1/notebook.md` (commit 8ee82b7,
   24 Nov 2026 15:42 UTC) states and proves on paper exact π₂(N), G(2n), Sophie Germain, fixed k-tuples,
   semiprimes and n²+1, with a numerical validation; `research/next/review-x1.md` referees it;
   `research/next/lean-twins/` (commit 47ed17e, 24 Nov 16:37 UTC) claims a machine-checked proof of exact
   π₂(N) on a Turing machine in T_C(N), built directly on Ni's release v0.1 without his general theorem.
   Ni's general theorem is first visible to me in `paper/full_paper.pdf` of his repository (commit
   ddc47c2, author date 24 Nov 17:55 UTC; the 15–17 Nov announcement only "expects" Mertens) and on
   Hexagon on 1 Dec. H56 is therefore a re-test, not a new
   hypothesis. I did not rebuild lean-twins (not permitted here); its claim is quoted, not verified.
3. **What this note adds** to x1 / review-x1 / lean-twins: the reduction to Theorem 10.4 with every
   hypothesis checked (§4); a precision statement that removes the k-dependence of the error budget (Ni's own
   tables at precision β suffice for every fixed number of indicators, §3, Proposition 3); the fixed-gap
   count (d), prime progressions, Chen-type counts and the approximation variant for non-integer sums
   (§5); a list of clean failures (§6); a Mathlib-only Lean core including Ramanujan's sum (§9); an
   independent numerical check with the paper's parameters (§8); and a dated novelty check (§7).

Status of the machine-level statements: **all of them are conditional** on (i) Ni's Theorem 10.4, whose
paper proof is a one-page sketch and whose Lean proof (`admissible_sums_TM`, "development checkout") is
not in the public repository as of today and is not covered by the paper's dual-kernel audit; or
alternatively on Ni's Theorems 2.6, 2.8, Corollary 2.9 plus the bookkeeping of §3.3 below; and (ii) the
counting engine of Hexagon 2610.00577, formalised by its authors and not refereed by humans. These are
asymptotic reductions with enormous constants. They give no practical algorithm and prove nothing about
the twin prime or Goldbach conjectures.

Summary table.

| claim | verdict | tag |
|---|---|---|
| (a) π₂(N); any fixed k-tuple n+h₁,…,n+h_k | holds | [V: Thm 10.4] after Prop. 7 [P]; π₂ also claimed in Lean in `lean-twins` |
| (b) r(N) = #{(p,q): p+q=N}; decide "N is a sum of two primes"; minimal Goldbach partition | holds | [V: Thm 10.4] after Prop. 7; bisection [C: Thm 2.10 or 2.8] |
| (c) #{n ≤ X : f(n) prime}, fixed f ∈ ℤ[t] | holds, time 2^{O_f(b/√log b)} = X^{o(1)} | [V: Thm 10.4] after Prop. 7 |
| (d) consecutive primes at distance exactly g, fixed g | holds, cost exponential in g | [V: Thm 10.4] after Prop. 7 and inclusion–exclusion [P] |
| (d′) the same uniformly in g, maximal gap below N | fails | [F] §6.2 |
| (e) Sophie Germain / safe primes, prime k-term progressions, linear and polynomial prime patterns in O(1) variables, Chen-type counts, Ω(n)=k counts, squarefree counts, μ/λ correlations | holds | [V: Thm 10.4] after Prop. 7 |
| (e) Σ Λ(n)Λ(n+h) to within N^{-A}, any fixed A | holds by a modified proof | [P] Lemma 8 (paper proof on top of the proof of Thm 10.4; not verbatim) |
| (e) Σ Λ(n)Λ(n+h) "exactly as a rounded real" | not provable this way | [J] §6.3 |
| number of even N ≤ X that are not sums of two primes; "Goldbach holds up to X" in X^{o(1)} | fails | [F] §6.1 |
| growing k (k-tuples with k → ∞) | not covered; exponent O(k² b/√log b) with the available constants | [F]/open §6.4 |

---

## 1. What the engine interface allows (the budget)

The counting-package interface is this repository's
`lean-bridge-anthropic/bridge/EthFollowup/ModP/CntPackage.lean` (structure `CntPackage c₀`), described in
`parity-note/main.tex` §"The machine" and restated as Definition 2.4 of Ni's paper. For an input word w of
length n and a query word π with |π| ≤ R(w) ≤ n, the package provides for every g ≥ 2 a network on g nodes
whose value is the natural number Q(w,π), with

- total shared bits **U ≤ c₀(n+2)** (the essential condition),
- per-node parameter P ≤ c₀((n+2)/g + d(n)), d(n) = O(n^{3/4}),
- B, τ, state and context sizes ≤ q(n+g+2)^q, and Q(w,π) < 2^{q_b(n+2)}.

Proposition 2.5 (`GR.query_runs`) answers one query in time and space 2^{X_A(n)}, X_A(n) = A(n+2)/√log₂(n+2).
Packages come from *leveled arithmetic descriptions* (Theorem 2.6, `ArithLSpec.pkg_exists`): natural-number
variables, products x_u·y (y a variable or constant), linear chains with coefficient sums ≤ 32 per side,
comparisons; a description that is *spread with constant c_S* gives a package with c₀ = 2²²·c_S. With all
objects at level 0, c_S is the number of objects of each kind (Ni: 132 product slots for 33 equations).

Consequences for the present question:

1. Only the **length of the padded input word** and the **number of constraints** enter the exponent. The
   number of queries, their coefficients and all outside arithmetic may be polynomial (Theorem 2.8), and
   padding must be linear (Corollary 2.9).
2. A description with k copies of Ni's block has c_S = Θ(k), and its query word carries Θ(k) pole
   coordinates of Θ(β) bits, so the padded length is Θ(kβ). The proven bound is then U = O(k²β); the true
   number of shared bits is Θ(kβ), but no theorem in the library states that. **Everything below is for
   fixed k.**

---

## 2. Ni's method in one paragraph, and where a product enters

For n ≥ 2 (Lemma 3.1, 3.2, Proposition 3.3 at one n):

  1_P(n) = −μ(n)Λ(n)/log n = − Σ_{x∈Units(n)} Σ_{d|n} Σ_{y∈Units(d)} A(n,d,x,y),
  A(n,d,x,y) = (log(n/d)/log n)·e(x/n)·e(y/d).

Each of the four factors is a fixed analytic function at a rational point of [1,2) (Remark 3.4(b)), and is
replaced by a certified evaluator 𝔽(a/q) = (1/M) Σ_ℓ (R_ℓ/2^p)·tr_t(1/(P_ℓ/2^p − a/q)) (Definition 5.1) with
error ≤ δ_β = 2^{−6β−6} (Theorem 5.3), for M = 35β+185, p = 7β+32, t = 7β+25. Each truncated kernel is a
pair of signed integer quotients ⌊2^{t+p}q|X|/D⌋ (Lemma 5.7). Expanding the product of four evaluators and
splitting by sign bits (Lemma 7.2) turns the numerator into an integer combination of counts of solutions of
one 72-variable system (Proposition 7.4).

For a correlation, 1_P(n)·1_P(n′) with n′ = n+2 (or n′ = N−n, or n′ = f(n)) is the product of two such
triple sums: a sum over (d₁,x₁,y₁; d₂,x₂,y₂) of a product of **eight** factors. The summation variables of
the two copies are independent given (n, n′), and the only constraint that mentions both copies is the link
n′ = n+2. Nothing else is needed: no cross terms arise because the product of two sums is the sum over
pairs of the products.

---

## 3. Pure mathematics (independent of the engine)

### 3.1 Identities

**Lemma 0 (pattern counts as amplitude sums) [P, Lean].** Let V be a finite set, k ≥ 1, and
arg_i : V → ℕ (i < k). Then

  #{v ∈ V : arg_i(v) prime for all i} = Σ_{v∈V} Π_{i<k} (−μ(a_i)Λ(a_i)/log a_i),  a_i = arg_i(v),

with the convention t/0 = 0 (so arguments 0 and 1 contribute 0). If all arguments are ≥ 1, each factor
equals −Σ_{x,d,y} A(a_i,d,x,y), so the count is (−1)^k times a sum, over V and k independent index triples,
of products of 4k analytic values.

Proof. Lemma 3.1 of the paper gives the pointwise identity for n ≥ 2; for n ∈ {0,1}, Λ(n) = 0. A product
of indicators is the indicator of the conjunction. The second statement is Lemma 3.2 applied to μ(n) and
to each μ(d) in Λ = μ ∗ log, and distributivity. ∎

Lean (`research/ports/lean/PortsLean/PrimeCorrelation.lean`, `PrimeCorrelationRamanujan.lean`):
`amp_eq_ind`, `constellation_card`, `twin_card`, `goldbach_card`, `poly_card`; `ramanujan_sum`
(μ(d) = Σ_{x∈Units(d)} e(x/d), proved from Mathlib's primitive roots and Möbius inversion),
`ind_eq_phase_sum`, `twin_phase_sum` (the eight-factor sum for shift h, written out).

Instances. π_h(N) := #{n ≤ N : n+h₁,…,n+h_k prime}: V = {0..N}, arg_i(n) = n+h_i. Goldbach:
r(N) = #{(p,q) prime, p+q = N} with V = {(a,c) : a+c = N}. Polynomial values: V = {0..X}, arg(n) = f(n).

### 3.2 Error analysis: one indicator, then products

Fix β ≥ 1 and certified tables at precision β (Definition 5.1) for L_j (j ≤ β), I_k (1 ≤ k ≤ β) and E.
For 2 ≤ n ≤ 2^β put, with B(n,d,x,y) = L̃(n/d)·Ĩ(n)·Ẽ(n,x)·Ẽ(d,y) as in Theorem 5.5,

  P̃_β(n) = − Σ_{x∈Units(n)} Σ_{d|n} Σ_{y∈Units(d)} B(n,d,x,y),  and P̃_β(n) = 0 for n < 2.

**Lemma 1 (one indicator) [V: proofs of Prop. 3.3, Lemma 3.5, Thm 5.5; abstract form in Lean].** For all
n ≤ 2^β,

  |P̃_β(n) − 1_P(n)| ≤ n·φ(n)·(12+10β)·δ_β ≤ η_β := 22·2^{−3β−6}.

Proof. At every index with n ≤ 2^β the proof of Theorem 5.5 gives |B − A| ≤ (12+10β)δ_β (it uses only
m, n ≤ 2^β, Theorem 5.3 and Lemma 5.4). By Lemma 3.5 there are φ(n)·n index triples at n. Finally
n² ≤ 2^{2β} and 12+10β ≤ 22·2^β. ∎ (Lean: `indicator_approx` proves "amplitudes within ε ⇒ indicator
within n²ε" for an arbitrary family B; the analytic input |B − A| ≤ (12+10β)δ_β is Ni's and is not
re-proved here.)

This is the per-n form of Proposition 3.6. It answers the worry recorded in `research/next/ideas-big.md`
("the approximations for composite n might not be uniformly bounded"): the approximate indicator is
uniformly within η_β < 0.043 of {0,1} at every n ≤ 2^β, prime or composite.

**Lemma 2 (product stability) [P, Lean `prod_sub_prod_le`].** Let a_i, b_i ∈ ℂ (i < k) with |a_i| ≤ 1 and
|b_i − a_i| ≤ η. Then |Π b_i − Π a_i| ≤ (1+η)^k − 1.

Proof. Induction on k. For k = 0 both products are 1. For the step,
Π_{i≤k} b_i − Π_{i≤k} a_i = b_k(Π_{i<k} b_i − Π_{i<k} a_i) + (b_k − a_k)Π_{i<k} a_i, |b_k| ≤ 1+η and
|Π a_i| ≤ 1, so the difference is at most (1+η)((1+η)^k − 1) + η = (1+η)^{k+1} − 1. ∎

Note the difference from Lemma 5.4 of the paper, which telescopes over the four *amplitude factors*
(of sizes up to β). Here the telescoping is over *indicators*, whose true values are 0 or 1. This is why
the precision does not have to grow with the number of indicators.

**Proposition 3 (exact rounding for patterns with the paper's tables) [P given Lemma 1; Lean
`constellation_round`, `twin_round`, `goldbach_round` for the abstract statement].** Let V be finite and
arg_i : V → {0,…,2^β} (i < k) with k·|V| ≤ 2^{3β−1}. Then

  | Σ_{v∈V} Π_i P̃_β(arg_i(v)) − #{v : all arg_i(v) prime} | ≤ |V|·((1+η_β)^k − 1) < 1/2,

so ⌊Re Σ_v Π_i P̃_β(arg_i(v)) + 1/2⌋ is the pattern count. In integers: every P̃_β(n) lies in s^{−4}ℤ[i],
s = M·2^{p+t}, so Z := s^{4k} Σ_v Π_i P̃_β(arg_i(v)) ∈ ℤ[i] and the count is ⌊(2 Re Z + s^{4k})/(2 s^{4k})⌋.

Proof. By Lemmas 1 and 2 each term has error ≤ (1+η_β)^k − 1 ≤ e^{kη_β} − 1. From k|V| ≤ 2^{3β−1} and
|V| ≥ 1 we get kη_β ≤ 22·2^{−7} < 1, and e^x − 1 ≤ (e−1)x < 2x on [0,1]. So the total error is below
2k|V|η_β = 44·k|V|·2^{−3β−6} ≤ 44·2^{−7} < 1/2. The integer form is Lemma 5.7 and
⌊A/D + 1/2⌋ = ⌊(2A+D)/(2D)⌋. ∎

Instances (all with the paper's own M_β, p_β, t_β; only β is chosen):

| problem | V | β needed | k·|V| ≤ 2^{3β−1}? |
|---|---|---|---|
| π₂(N), shift h | {2..N} | N+h ≤ 2^β; β = b(N)+1 works for h = 2 | 2N < 2^{β+1} ≤ 2^{3β−1} for β ≥ 1 |
| r(N) | {2..N−2} | N ≤ 2^β; β = b(N) | 2N ≤ 2^{β+1} |
| k-tuple | {2..N} | N+h_k ≤ 2^β | needs k ≤ 2^{2β−1} |
| f(n), deg D, n ≤ X | {1..X} | max f ≤ 2^β, β = D·b(X)+O_f(1) | yes |
| k-term prime progressions below N | {(a,q)} ⊂ [1,N]² | N ≤ 2^{β−1} | kN² ≤ 2^{3β−1} if k ≤ 2^{β+1} |

So **Ni's precision β = b(N)+1 and his table already suffice for twin primes for every N ≥ 0**, as the
`lean-twins` README states (its `twin_budget`, `twin_round`), and for every fixed pattern once β is the
bit length of the largest prime argument. The budget (2k+1)β′ of `x1/notebook.md` §2 and the remark
"precision grows with k" in `review-x1.md` §3 are correct but unnecessarily large.

Checks of H56 item (ii): the number of index tuples (N⁵ for twins) never enters; the bound is
|V|·k·n²·ε-type, i.e. N³-type for twins. The required precision is O(b) bits and M = O(b) nodes.

### 3.3 From the rounded sum to counts (the direct route, without Theorem 10.4)

This subsection is what `lean-twins` formalises for k = 2; I state it for general patterns and give the
proofs, since two small lemmas are not in the paper.

Notation of §7 of the paper: a query index for one copy is q = (j_M, j_N, u, (ℓ_s, ι_s)_{s<4}, σ ∈ {0,1}⁴),
with coefficient γ(q) = Π_s c_s(ℓ_s, ι_s, σ_s) ∈ ℤ[i]. For n ≥ 2 let #_q(n) be the sum of Π_s κ_s(v) over
the bases v = (n,d,m,x,y) of the bin and branch of q **with first coordinate n** and sign pattern σ.

**Lemma 4 (per-n expansion) [V: proof of Prop. 7.3].** s⁴·P̃_β(n) = − Σ_q γ(q)·#_q(n).

Proof. The proof of Proposition 7.3 (reindexing, Lemma 7.1, Lemma 7.2 with W the bases of a bin) applies
with W replaced by the bases with first coordinate n and with weight ω ≡ 1. ∎

**Lemma 5 (fibre product) [P].** Let D be a level-0 description whose variables are partitioned into blocks
X₀, X₁,…,X_k and whose constraints are partitioned into C₀,…,C_k, where C₀ mentions only X₀ and, for
i ≥ 1, C_i mentions only X_i and one variable ν_i of X₀. Then

  #sol(D) = Σ_{t ∈ sol(C₀)} Π_{i=1}^k c_i(ν_i(t)),  c_i(n) = #{assignments of X_i satisfying C_i when ν_i = n}.

Proof. For a fixed assignment t of X₀ satisfying C₀ the remaining constraints are a conjunction of
constraints on the pairwise disjoint blocks X_i, so the solution set is a product. ∎

**Proposition 6 (linked description) [P from Lemmas 4, 5 and the proof of Prop. 7.4].** Let a pattern be
given by a level-0 description C₀ on variables X₀ of constant size whose solutions are determined by
(t₁,…,t_r), with prime-slot variables n₁,…,n_k ∈ X₀ (n_i ≥ 2 on every solution) and a weight ω(t), a
product of variables of X₀. For query indices q₁,…,q_k let D(q₁,…,q_k) consist of C₀, one multiplicity
variable w < x per weight variable x, and for each i a copy of Ni's one-query description for q_i
(Table 1 of the paper without the weight variable x₅) whose head variable x₀ is ν_i = n_i. Then

  #sol D(q₁,…,q_k) = Σ_{t∈sol(C₀)} ω(t) Π_i #_{q_i}(n_i(t)),
  s^{4k} Σ_t ω(t) Π_i P̃_β(n_i(t)) = (−1)^k Σ_{q₁,…,q_k} (Π_i γ(q_i)) · #sol D(q₁,…,q_k).

Proof. Proposition 7.4 is proved base by base: for each base v the solutions with that base are in
bijection with the values of the free variables, and all other variables are determined. Hence the number
of solutions of one copy with head value n is #_q(n). Lemma 5 gives the first identity; multiplying
Lemma 4 over i and summing over t gives the second. ∎

Sizes (H56 items (i) and (iii)). For k indicators and a link description with e₀ equations and v₀
variables:

- variables 72k + v₀ (Ni's block has 72 including one weight variable; `lean-twins`: 144), equations
  33k + e₀ (twins: 67), product slots and spread constant c_S = 4(33k + e₀) (twins: 268), package constant
  c₀ = 2²²·c_S;
- every variable is below 2^{5B+2}, B = 8β+45, exactly as in §7.2 of the paper, because Proposition 3
  keeps Ni's β; the box and the query word (24k parameters of B bits) fit after padding the input by a
  constant factor (4096 for twins in `lean-twins`, against 2048 in the paper);
- number of query tuples ((β+1)²·2·(2M)⁴·16)^k = O_k(β^{6k}); coefficients Π_i γ(q_i) are products of 4k
  table entries, computed outside the engine; signs are handled exactly as in the paper (the sign bit of X
  is a branch of the description, the sign of the imaginary part is the sign of V, known outside);
- each count is < 2^{q_b(n+2)}; the final answer is an integer combination of the counts followed by one
  rounding division.

The batch is non-adaptive, so Theorem 2.8 with Corollary 2.9 suffices (H56 item (v)).

---

## 4. The same results as instances of Ni's Theorem 10.4

**Definition (prime pattern).** A *prime pattern* consists of constants c, r, k and, for each N, a level-0
arithmetic description C_N⁰ computable from N in polynomial time, with at most c variables, products,
chains and comparisons, well formed at every size, such that every solution is determined by its first r
variables and has all variables below 2^{cβ} (β = b(N)+1); k designated variables n₁,…,n_k with n_i ≥ 2
on every solution; and a weight ω, a product of a fixed list of variables (possibly empty). Its *count* is

  C(N) = Σ_{t ∈ sol(C_N⁰)} ω(t)·Π_i 1_P(n_i(t)).

**Proposition 7 [P].** C(N) is a sum of 2^k admissible sums in the sense of Definition 10.3, each with 4k
analytic factors, and C(N) ∈ ℤ. Hence **[V: Thm 10.4]** there are a machine and a constant C computing
C(N) within T_C(N) steps.

Proof. For each slot i adjoin the variables d_i, m_i, x_i, y_i, a_i, a′_i, (u_i,v_i), (u′_i,v′_i) and the
constraints

- n_i = d_i·m_i, d_i ≥ 1, m_i ≥ 2;
- 1 ≤ x_i < n_i, x_i·u_i = 1 + n_i·v_i, u_i < n_i, v_i < x_i (Lemma 3.7: unique witness of gcd(x_i,n_i)=1);
- a_i = n_i + x_i, a′_i = d_i + y_i;
- branch ε_i = 1: d_i = 1, y_i = u′_i = v′_i = 0; branch ε_i = 2: d_i ≥ 2, 1 ≤ y_i < d_i,
  y_i·u′_i = 1 + d_i·v′_i, u′_i < d_i, v′_i < y_i.

Order the variables so that (t₁..t_r, d₁,x₁,y₁,…,d_k,x_k,y_k) come first. For each ε ∈ {1,2}^k this is a
level-0 description D_N^ε of constant size, computable from N in polynomial time; every solution is
determined by its first r+3k variables (the m_i, a_i, a′_i by equations, the Bézout pairs by the
uniqueness in Lemma 3.7); all variables are below 2·2^{cβ}. Its solutions are in bijection with the tuples
(t; (d_i,x_i,y_i)_i) where t ∈ sol(C_N⁰), d_i | n_i(t), d_i < n_i, d_i in the branch ε_i, x_i ∈ Units(n_i),
y_i ∈ Units(d_i).

Factors, 4 per slot: (−L_j)_j at m_i by rule (b) (m_i ≥ 1); (I_j)_j at n_i by rule (b) (n_i ≥ 2, so the
index j = ⌊log₂ n_i⌋ ≥ 1 and the pole of 1/log is avoided); E at a_i/n_i by rule (a)
(1 ≤ n_i ≤ a_i < 2n_i); E at a′_i/d_i by rule (a) (1 ≤ d_i ≤ a′_i < 2d_i). The sequence (−L_j) is
admissible because (L_j) is: the bound is the same and (P, −R) is a certified table for −h when (P, R) is
one for h. Weight ω.

The admissible sum of D_N^ε is F_ε(N) = Σ_t ω(t) Π_i [−Σ_{d_i<n_i in branch ε_i} Σ_{x_i} Σ_{y_i}
A(n_i,d_i,x_i,y_i)]. Summing over ε removes the branch restriction; the missing terms d_i = n_i vanish
because log 1 = 0; and by Lemmas 3.1, 3.2 the bracket summed over both branches is 1_P(n_i). So
Σ_ε F_ε(N) = C(N), an integer. ∎

**Lemma 9 (parameter packing) [P].** If the input is a tuple (N₁,…,N_j) of naturals (j fixed), encode it
as one natural N by a polynomial-time pairing with b(N) ≤ j·max_i b(N_i) + O(1). A pattern whose
description is computable from the tuple is a pattern in N, since Definition 10.3 only asks that D_N be
computable from N in polynomial time with variables below 2^{cβ}. The running time is
2^{O(b′/√log b′)} with b′ = max_i b(N_i). ∎

This gives counts in intervals, counts with a threshold (p ≤ P), and shifts h given as input.

What Proposition 7 does **not** check, because it is inside Theorem 10.4: that the proof of 10.4 is
correct as sketched (its "exact rounding" paragraph uses the crude bound k(H+1)^kδ with
H = 2^{c(cβ+1)}; it is consistent, and §3 above gives an independent and sharper argument for prime
patterns); and that the Lean theorem `admissible_sums_TM` has exactly the hypotheses of Definition 10.3
(the file is not public; I could not read it).

---

## 5. The corollaries, one by one

In each case "holds" means: C(N) is the count of a prime pattern, so Proposition 7 and Theorem 10.4
apply; alternatively §3.3 applies with Theorems 2.6, 2.8 and Corollary 2.9. The machine-level statements
are [C: Thm 10.4 and the engine].

### (a) Twin primes and fixed k-tuples — holds

π₂(N) = #{p ≤ N : p, p+2 prime} (the partner p+2 may exceed N; this is the convention of `lean-twins`).
Pattern: variables n, n′; constraints 2 ≤ n ≤ N, n′ = n+2 (one chain); r = 1, k = 2. For a tuple
0 ≤ h₁ < … < h_k: n_i = n + h_i, n ≥ max(0, 2−h₁), k chains.

- (i) bits: 2 copies of Ni's 72-variable block plus one link equation; every variable < 2^{5B+2};
  144 variables, 67 equations, c_S = 268. Constant factor ≈ 2 against π(N).
- (ii) error: Proposition 3 with Ni's β and tables; rigorous total error ≤ 88·2^{−2β−6}.
- (iii) terms: (β+1)⁴·4·(2M)⁸·2⁸ = O(β¹²) queries.
- (iv) edge cases: n ∈ {0,1} excluded by n ≥ 2 (the identity of Lemma 3.1 is not used there); d = 1 is
  the branch u (Units(1) = {0}, no Bézout witness); m = 1 is excluded and contributes 0 since log 1 = 0;
  x ≥ 1 automatically for n ≥ 2; the dyadic arguments m/2^j, n/2^j and the ratios (n+x)/n, (d+y)/d lie
  in [1,2); the index of I is ≥ 1 because n, n+2 ≥ 2; the table must cover arguments up to N+2, which
  β = b(N)+1 does. Inadmissible tuples such as (n, n+1) or (n, n+2, n+4) need no special treatment: the
  count is still exact (numerically confirmed in `x1/notebook.md` §5).
- (v) batching: non-adaptive.

Corollaries [C: Thm 2.10 for the bisection, see the caveat in §10]: the largest twin pair ≤ N; whether
[a,c] contains a twin pair (two calls); Σ_{p≤N twin} p^e (weight ω = n^e).

### (b) Goldbach — holds

r(N) = #{(p,q) primes : p+q = N}. Pattern: variables n₁, n₂ with n₁ + n₂ = N (N is a constant of the
description, read from the input exactly as Ni's bound N), n₁, n₂ ≥ 2; r = 1, k = 2. Adding n₁ ≤ n₂
gives the number of unordered partitions directly. Odd N are allowed (then r(N) = 2·1_P(N−2)); N < 4
gives an empty system and r = 0. β = b(N) suffices in Proposition 3.

Consequences: (1) a deterministic T_C(N) test of "N is a sum of two primes", i.e. a T_C(N) verification
or refutation of Goldbach at one even N; (2) with Lemma 9, R(N;P) = #{p ≤ P : p, N−p prime} in T_C(N),
and by bisection on P the minimal Goldbach partition of N in b·T_C(N) (caveat §10); (3) the ternary
count #{p₁+p₂+p₃ = N} (r = 2, k = 3).

### (c) Prime values of a fixed polynomial — holds, with f-dependent constants

For f ∈ ℤ[t] of degree D ≥ 1: variables n ≤ X, the powers t₂ = n·n, …, t_D = t_{D−1}·n, and the value
variable n₁ ≥ 2 with the chain Σ_{a_i>0} a_i t_i + a₀⁺ = n₁ + Σ_{a_i<0} |a_i| t_i + a₀⁻ (split into
several chains with non-negative partial sums when a side has coefficient sum above 32; coefficients
enter as products with constants). Values f(n) < 2 have no solution with n₁ ≥ 2 and are correctly not
counted. r = 1, k = 1 (this is one indicator, at a polynomial argument: it is the least "correlational"
of the claims and is close to Corollary 10.5(1)–(2), but it is not listed there).

The primes involved are as large as X^D, so the copy has Θ(D·b) bits per variable and β ≈ D·b(X): the
time is 2^{O_f(b/√log b)} = X^{o(1)} with the constant growing with deg f. Several polynomials at once
(Bateman–Horn patterns f₁(n),…,f_k(n) all prime), and polynomials in a fixed number of variables (e.g.
#{(x,y) : x²+y⁴ ≤ N prime}), are patterns in the same way.

### (d) Consecutive primes at distance exactly g — holds for fixed g

For even g ≥ 2 and odd p, p+j is even for odd j, so only even j matter:

  G_g(N) := #{p ≤ N : p, p+g prime, no prime in (p,p+g)}
         = Σ_{S ⊆ {2,4,…,g−2}} (−1)^{|S|} π_{{0,g}∪S}(N),

because Π_{j}(1 − 1_P(p+j)) = Σ_S (−1)^{|S|} Π_{j∈S} 1_P(p+j) and p = 2 never satisfies p+g prime. This
is a signed sum of 2^{g/2−1} tuple counts with at most g/2+1 indicators each, hence of at most
2^{g/2−1}·2^{g/2+1} = 2^g admissible sums with at most 2g+4 factors. [P for the identity; then (a).]
For g = 1 the count is 1_{N≥2}; for odd g ≥ 3 it is 0.

The dependence on g is exponential in the number of sums and at least linear (quadratic with the
available constants) in the exponent. It is not constant: see §6.2.

### (e) Further instances

All "holds" entries are prime patterns or direct admissible sums.

- **Sophie Germain / safe primes**: n′ = 2n+1. Cunningham chains of fixed length. Holds.
- **Linear patterns** (Hardy–Littlewood / Green–Tao–Ziegler counts): #{v ∈ [1,N]^r : ψ₁(v),…,ψ_k(v) all
  prime} for fixed affine-linear forms ψ_i with integer coefficients; in particular the number of k-term
  arithmetic progressions of primes below N (variables a, q; n_i = a + i·q). Holds for fixed r, k.
- **Chen-type counts**: #{p ≤ N : p+2 is prime or a product of two primes} =
  π₂(N) + #{(p; q₁ ≤ q₂) : p+2 = q₁q₂, all prime} (k = 2 and k = 3). Holds. Unique factorisation makes the
  ordered pair (q₁ ≤ q₂) a unique witness.
- **Ω(n) = k**: #{n ≤ N : Ω(n) = k} = #{p₁ ≤ … ≤ p_k prime : Π p_i ≤ N}. Holds for fixed k; k = 2 is the
  semiprime count. (ω(n) = k also fits, using the prime-power indicator Σ_{p|q} 1_P(p)Λ(q)/log p, at the
  cost of 7 factors per prime power; not checked in detail.)
- **Squarefree counts**: Q(N) = Σ_{d²m ≤ N} μ(d): variables d, m, d·d, d·d·m ≤ N, one phase factor
  (as Corollary 10.5(3)). Holds. Correlations #{n ≤ N : n, n+1 squarefree} with two copies. Holds.
- **Möbius / Liouville correlations**: Σ_{n≤N} μ(n)μ(n+h), Σ λ(n)λ(n+h) (λ(n) = Σ_{d²|n} μ(n/d²)):
  two phase factors, integer-valued. Holds.
- **Λ-correlations**: Ψ_h(N) = Σ_{n≤N} Λ(n)Λ(n+h) = Σ over (n; d₁,y₁; d₂,y₂) of
  log(n/d₁) log((n+h)/d₂) e(y₁/d₁) e(y₂/d₂): four factors, real but not an integer, so Theorem 10.4 does
  not apply verbatim.

**Lemma 8 (approximation variant) [P, paper proof on top of the proof of Thm 10.4].** Let F be a finite
sum of admissible sums (no integrality assumed) and A ≥ 1 fixed. There are a machine and a constant C
that on input N output an integer Y with |Y·2^{−Aβ} − Re F(N)| ≤ 2^{−Aβ} within T_C(N) steps.

Proof. In the proof of Theorem 10.4 the approximant is Z_N/s^k with Z_N ∈ ℤ[i] obtained from the batch,
and |Z_N/s^k − F(N)| ≤ 2^{c₁β − 7β′} for a constant c₁. Choose β′ = C₁β with 7C₁ ≥ c₁ + A + 1, so the
error is ≤ 2^{−Aβ−1}, and output Y = ⌊(2^{Aβ+1} Re Z_N + s^k)/(2 s^k)⌋, the nearest integer to
2^{Aβ} Re Z_N/s^k; this costs polynomial time outside the engine and adds an error ≤ 2^{−Aβ−1}. The
integrality of F is used in the proof of 10.4 only for the final rounding. ∎

Hence Ψ_h(N), Σ_{p≤N, p+2 prime} log p·log(p+2), and (using the admissible factor 2^{−j}/z for 1/n) the
partial sums Σ_{p≤N twin}(1/p + 1/(p+2)) of Brun's constant, each to within N^{−A}, in T_C(N). The Lean
theorem of Ni requires integrality, so this variant has no formal counterpart.

---

## 6. What fails, and exactly where

### 6.1 Goldbach on a range, exceptional sets [F]

E(X) = #{N ≤ X even : r(N) = 0} is not a prime-pattern count. The method evaluates sums of *products of
a bounded number of indicators*; 1[r(N) = 0] = Π_{p ≤ N/2}(1 − 1_P(p)1_P(N−p)) has an unbounded number
of factors, and as a function on {0,1}^m its unique multilinear representation Π(1−z_i) has degree m, so
no bounded-degree polynomial in the indicator values equals it. Using the least Goldbach prime as a
unique witness requires "N−p′ composite for all primes p′ < p", again an unbounded product unless p is
bounded by a constant P₀; for constant P₀ one gets the count of N ≤ X with a partition whose smaller
prime is ≤ P₀ (2^{π(P₀)} pattern counts), which does not decide Goldbach on [4,X] because the least
Goldbach prime is not known (or expected) to be bounded. Verifying Goldbach for all N ≤ X by this method
costs X/2 calls, i.e. X^{1+o(1)}, no better than sieving. This is an obstruction for the method as
formulated, not a lower bound for the problem.

### 6.2 Gaps uniformly in g; maximal gaps [F]

For gap exactly g the construction needs 2^{g/2−1} sums and descriptions with Θ(g) copies. With the
constants available (c₀ = 2²²c_S, c_S = Θ(g), padded length Θ(gβ)) the exponent is O(g²·b/√log b); even
with an optimal accounting it would be Θ(g·b/√log(gb)). Subexponential-in-b behaviour needs
g = o(√log b) at best (and uniformity of the package in g is not proved at all), whereas the typical gap
near N is ≈ 0.69·b. So the histogram of gaps, the count of gaps ≥ g for g ≍ log N, and the maximal gap
below N are out of reach. Equivalently, "no prime in (p, p+g)" is a zero-test of an inner count, the
same obstruction as 6.1.

### 6.3 Exact rounding of non-integer sums [J]

Lemma 8 gives Ψ_h(N) to within N^{−A}. Deciding ⌊Ψ_h(N) + 1/2⌋ for every N would need a lower bound for
the distance of Σ c_{p,q} log p·log q from the half-integers; no such bound is known (it is a statement
about quadratic forms in logarithms of primes, beyond Baker-type results). A machine that raises the
precision until the rounding is determined is correct on every input on which it halts, but its halting
within T_C(N) for all N is not provable here. Integer-valued substitutes (pattern counts, polynomially
weighted pattern sums) are exact.

### 6.4 Growing k [F with the available constants]

See §1. Proposition 3 shows the precision does not grow with k, but the description and the padded input
do. With the stated theorems the exponent is O(k²b/√log b) and nothing is proved uniformly in k. All
statements are for fixed k (and fixed r, deg f, g).

### 6.5 Things that were suspected to fail and do not

- "The product needs cross terms the network cannot share": no. The copies share only the link variables;
  Lemma 5.
- "The number of index tuples (N⁵, N⁶) forces precision 5β or more": no. Proposition 3.
- "Approximate indicators at composite n may be unbounded": no. Lemma 1.
- "The Λ·μ identity at n < 2": the patterns impose n_i ≥ 2; in the Lean identity the convention t/0 = 0
  makes the statement true for all n.

---

## 7. Novelty and context (searched 4 Dec 2026)

**Classical state of the art** (what I could confirm, with sources):

- **π₂(N).** T. Oliveira e Silva, *Tables of values of pi(x) and of pi2(x)*,
  https://sweet.ua.pt/tos/primes.html : "In contrast to pi(x), the only know way to count the number of
  twin prime pairs with p<=x, denoted by pi2(x), is to generate them all." The sage-devel post
  https://groups.google.com/g/sage-devel/c/Q8Ly-wQyhgM (2009) says the same: "there is no Legendre's
  formula, no LMO combinatorial method, no analytic method for calculating the twin prime counting
  function". I found no later sublinear method. So the best known is sieving, N^{1−o(1)}.
  arXiv:2610.13365 (*Short recurrences and straight-line programs for primes*) gives a short
  straight-line program for twin-prime counts with integers of exponential bit length; it bounds
  operations, not time (seen via search summary and `x1/notebook.md`; not re-read).
- **Goldbach.** Range verifications enumerate minimal partitions by sieving (Oliveira e Silva, Herzog,
  Pardi, to 4·10¹⁸; https://sweet.ua.pt/tos/goldbach.html). For a single N, I know of no rigorous
  deterministic method to decide whether r(N) > 0 faster than testing the ≈ N/(2 log N) primes p ≤ N/2
  (the search for a small p is fast in practice but has no proven bound, since a bound would prove
  Goldbach). Exact r(n) for all n ≤ N costs about N log N by a convolution. I found no source stating a
  worst-case bound for one N; this sentence is my assessment, not a citation.
- **n²+1.** J. Grantham and H. Graves, arXiv:2502.03513, compute all primes m²+1 up to 6.25·10²⁸ by
  sieving; tables of Wolf and Gerbicz before that. Cost X^{1+o(1)} in the bound X on m (the running time
  O(B^{1/2} log log B) in B = X² is taken from a search summary of that paper; I did not read the PDF).
- **π(N), Mertens, squarefree.** N^{1/2+o(1)} for π(N) and M(N) and Õ(N^{1/3}) for squarefree counts
  (Hirsch, Kessler, Mendlovic, arXiv:2212.09857; Pawlewicz, arXiv:1107.4890 for Õ(N^{2/5})), before the
  engines.
- **Σ Λ(n)Λ(n+h), Chowla sums, k-tuples, prime progressions.** Nothing better than enumeration is known
  to me; I found no source claiming otherwise.

**Since October 2026.**

- Ni's paper: Corollary 10.5 lists Σ f(p), π(N;q,a) with its sum, and M(N). No twin primes, Goldbach,
  tuples or polynomial values anywhere in the ten sections.
- Ni's repository github.com/6teamFurina/prime-algorithm, cloned today: HEAD ddc47c2 (24 Nov, "Create
  full_paper.pdf"), tag v0.1-verified = febd5a5. A search of all files for "twin", "Goldbach" and
  "Admissible" finds nothing except inside the PDF's §10. `AdmissibleTheorem.lean` and
  `AdmissibleCorollary.lean` are **not in the public repository**.
- Hexagon API (`/api/v1/works?q=…&sort=newest`), queries: twin prime, Goldbach, prime counting, prime
  constellation, Ramanujan sum, counting package, Mertens, prime tuples, Bateman-Horn, prime gaps,
  Sophie Germain, primes, N^{o(1)}, exponential time hypothesis, 3-SAT, counting engine, semiprime,
  squarefree, n^2+1, and a few more. The engine-based number-theory works found are 2610.00600
  (factoring), 2610.00711, 2611.00115, 2611.00116, 2611.00149 and 2612.00123. **No work claims twin-prime
  or Goldbach counts via the engines.** The Goldbach and twin-prime hits (e.g. 2611.01394, 2611.01454,
  2612.00241) are analytic number theory. Only titles and authors were read.
- Web search (two engines) for an N^{o(1)} or subexponential exact twin-prime or Goldbach algorithm:
  nothing beyond Ni's announcement (alphaXiv "2611.sublinear-prime-counting-deterministic-finding", found
  but not opened).
- This repository: `research/next/x1/notebook.md`, `review-x1.md`, `lean-twins/` (24 Nov), and for
  parities `research/primes-rh/p2/notebook.md` §5.1.

**Assessment.** The statements are new relative to the classical literature and are a large jump
(N^{1−o(1)} → N^{o(1)} for π₂ and for a single Goldbach instance). Relative to Ni's paper they are
corollaries of his Theorem 10.4 that he does not state. Relative to this repository they are not new:
H56 repeats Finding 1 of `research/next/LOGBOOK.md`. The contribution that can be claimed is "first to
state and (for π₂) to machine-check these corollaries", with the dates above; the method is Ni's.

**Could not open / not done:** Ni's development checkout (not public); the Hexagon PDFs of works other
than 2612.00123; any MathOverflow discussion of sublinear twin-prime counting (none found); the body of
arXiv:2502.03513 and arXiv:2610.13365.

---

## 8. Numerical check

`check.py` (this folder), output in `check.out`; run `python3 check.py 500 40` (81 s; peak memory about 1.1 GB, all of it in the last check). Tables
are built by rounding mpmath values at p+96 bits (measured distance 0.70·2^{−p}; tolerance 2·2^{−p});
everything after that is exact integer arithmetic with the paper's M = 35β+185, p = 7β+32, t = 7β+25 and
the kernel quotients of Lemma 5.7. P̃(n) is assembled by distributivity, which is an exact identity on the
approximants.

| check | parameters | result |
|---|---|---|
| exact identity with exact Ramanujan sums, float logs, N = 300 | — | max\|ind − 1_P\| = 1.5·10⁻¹⁶; twin sum 19.000000000; r(300) = 42.000000000 |
| Lemma 1, n ≤ 502 | β = 10, M = 535, p = 102, t = 95 | max\|P̃(n) − 1_P(n)\| = 2^{−87.4}; largest ratio to the bound n²(12+10β)δ_β: 1.5·10⁻¹¹ |
| π₂(N′) for all 2 ≤ N′ ≤ 500 | same | 0 rounding failures; π₂(500) = 24; max error 2^{−83.1} (rigorous bound 2^{−21.0}) |
| r(N′) for all 4 ≤ N′ ≤ 500, even and odd | same | 0 failures; max error 2^{−81.5}; no even N′ with r = 0 |
| consecutive primes p ≤ 500 at distance g = 2, 4, 6, 8 | same; 1, 2, 4, 8 tuple sums, up to 5 indicators | 24, 26, 24, 7: all correct |
| #{n ≤ 40 : n²+1 prime} | β = 12, M = 605 | 12, correct at every prefix; #{p ≤ 40 : p, p²+1 prime} = 1 |
| 8-factor partitioned expansion (Proposition 6 for twins), N = 3 | scaled-down tables M = 3, p = 14, t = 12 | 12 bases, 1 171 250 non-empty query classes; Σ_q γ(q)#(q) equals the direct numerator bit for bit |

The last line checks the sign conventions of Lemma 7.1 and the count structure of Proposition 6 on the
doubled system (both branches d = 1 and d ≥ 2 occur); it does not run the engine and does not check the
network compiler. The observed errors are ≈ 60 bits below the rigorous bounds, as in
`x1/notebook.md` §5. Earlier, larger runs (N ≤ 2000, patterns with 3 and 4 indicators) are in
`research/next/x1/results.out`.

---

## 9. Lean status

Project `research/ports/lean` (Lean 4.36, Mathlib v4.36.0), two new files, both built with
`lake build PortsLean.PrimeCorrelation PortsLean.PrimeCorrelationRamanujan`; no `sorry`, no `axiom`, no
`native_decide`; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every theorem
listed. They are imported by `PortsLean.lean`.

Formalised (pure mathematics only):

| Lean name | statement |
|---|---|
| `amp_eq_ind` | −μ(n)Λ(n)/log n = 1_P(n) for every n ∈ ℕ |
| `ind_eq_divisor_sum` | 1_P(n) = −(log n)^{−1} Σ_{d\|n} μ(n)μ(d) log(n/d) |
| `ramanujan_sum` | Σ_{x∈Units(d)} e(x/d) = μ(d) for d ≥ 1 |
| `ind_eq_phase_sum` | 1_P(n) = −Σ_{x∈Units(n)} Σ_{d\|n} Σ_{y∈Units(d)} A(n,d,x,y), n ≥ 1 |
| `twin_phase_sum` | #{1 ≤ n ≤ N : n, n+h prime} as the sum over two independent index triples of products of two amplitudes |
| `constellation_card`, `twin_card`, `goldbach_card`, `poly_card` | Lemma 0 and its three instances |
| `indicator_approx` | amplitudes within ε ⇒ approximate indicator within n²ε (per-n Proposition 3.6) |
| `prod_sub_prod_le` | Lemma 2 |
| `floor_re_add_half` | distance < 1/2 from an integer ⇒ rounding is exact |
| `constellation_round`, `twin_round`, `goldbach_round` | Proposition 3 in abstract form: any P̃ within η of 1_P and \|V\|((1+η)^k − 1) < 1/2 ⇒ exact count |

Not formalised here: the Cauchy quadrature and Theorem 5.3 (so the numerical value η_β = 22·2^{−3β−6} of
Lemma 1), the integer form, Lemmas 4–5 and Proposition 6, Proposition 7 as a Lean instance of
`admissible_sums_TM`, Lemmas 8–9, and every machine-level statement. **The machine-level statements
remain paper proofs conditional on Ni's Theorem 10.4 (or on his Theorems 2.6, 2.8, 2.9 with §3.3) and on
the engine.** For π₂ only, `research/next/lean-twins` claims the full chain in Lean on top of Ni's
release; it was built with prebuilt oleans on 24 Nov, without a from-scratch build or a second kernel,
and I did not rebuild it. Neither Anthropic's nor Ni's development was built for this note.

---

## 10. What is unproved or unchecked

1. Theorem 10.4 itself: sketch proof in the paper; Lean proof not public; not in the audited release.
   Everything tagged [V: Thm 10.4] inherits this.
2. The engine (Hexagon 2610.00577): formalised by its authors; not refereed by humans; Ni's results are
   not independently reproduced by us beyond what `lean-twins` re-ran.
3. Bisection corollaries (largest twin pair ≤ N, minimal Goldbach partition): Theorem 2.10 asks for the
   count machine as a stepped program with polynomial-time steps; the proof of 10.4 produces one, its
   statement does not. Alternatively run the bisection as one adaptive batch over the package
   (Theorem 2.8), putting the threshold in the query word. On paper this is routine; it is not written
   out or formalised.
4. Lemma 8 (non-integer sums) and Lemma 9 (packing) are paper arguments; Lemma 8 modifies the proof of
   10.4 rather than using its statement.
5. Proposition 6 is proved from the *proofs* of Propositions 7.3 and 7.4 (per-n versions), not from
   their statements; for k = 2 with the shift link it is what `TwinKernelCount.lean` and
   `TwinQueryExpansion.lean` are said to formalise.
6. Uniformity in k, g, deg f: nothing is proved; constants are not extracted. Ni's own estimate
   N₀ ≈ 2^{2^{4C²}} for the crossover with N^{1/2} applies with a larger C.
7. The classical-complexity statements for a single Goldbach instance and for Λ-correlations are my
   assessment after a negative search, not citations.

---

## 11. The most striking corollaries, stated honestly

All are of the form "there exist a deterministic Turing machine and a constant C (depending on the
fixed pattern) such that on every input the machine halts within T_C steps with the stated output",
conditional on Theorem 10.4 of Hexagon 2612.00123 and on the counting engine of Hexagon 2610.00577.
They are asymptotic reductions; the constants are astronomically large; they are of no practical use
and say nothing about the infinitude of twin primes or the truth of Goldbach's conjecture.

1. **Twin primes.** π₂(N) exactly, in time N^{o(1)}. Previously "the only known way … is to generate
   them all" (N^{1−o(1)}). Also the largest twin pair below N and whether an interval contains one.
2. **Goldbach at one N.** r(N) exactly, hence a deterministic N^{o(1)} decision of whether a given N is
   a sum of two primes, with the minimal partition when it exists. Previously about N/log N primality
   tests in the worst case. Verifying Goldbach up to X is *not* accelerated (§6.1).
3. **n²+1.** #{n ≤ X : n²+1 prime} exactly in time X^{o(1)}; more generally prime values of fixed
   polynomials and Bateman–Horn patterns. With Ni's Corollary 1.1 (a prime in a given interval, which
   covers Legendre's (n², (n+1)²) for a given n), the counting or decision form of each of Landau's four
   problems at a given height is computable in N^{o(1)}.
4. **Prime patterns in general.** For fixed integer affine or polynomial forms in a fixed number of
   variables, the exact number of points of a box at which all forms are prime: prime k-tuples
   (Hardy–Littlewood counts), k-term arithmetic progressions of primes (Green–Tao counts), Sophie
   Germain primes, Chen-type counts, numbers with exactly k prime factors.
5. **Fixed prime gaps.** The exact number of consecutive primes below N at distance g, for each fixed g
   (cost exponential in g).
6. **Correlations of μ, λ, μ², Λ.** Exact Chowla-type sums Σ μ(n)μ(n+h) and squarefree correlations;
   Σ Λ(n)Λ(n+h) and partial sums of Brun's constant to within N^{−A}.

Files: `notes.md` (this file), `check.py`, `check.out`; Lean in
`research/ports/lean/PortsLean/PrimeCorrelation.lean` and `PrimeCorrelationRamanujan.lean`.
