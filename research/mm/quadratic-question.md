# Does degree > 2 help when computing several quadratic forms over F₂?

Tags: **[K]** quoted from a source, with location; **[R]** proved here; **[N]** computed here
(the method of verification is stated); **[C]** conjecture or open question.
Programs and data: `tools/mcq/` (its README documents every program). Nothing here is
peer-reviewed.

## 0. Result in brief

The question: for a set F of quadratic Boolean functions, is the multiplicative complexity
MC(F) (fewest AND gates in a circuit over {AND, XOR, 1}) equal to the quadratic complexity
MC_q(F) (the same, when every AND gate multiplies two affine functions of the inputs)?

* **The answer is no, and this was first shown by someone else three days before this work.**
  [K] Y. Obuchi, *Six AND Gates Beat Seven*, research note dated 2026-11-25 (not
  peer-reviewed), gives five quadratic forms in six variables with MC = 6 < 7 = MC_q. See §1.
* **[N] An independent, different counterexample with four forms** (found here by exhaustive
  search before the note above was known to us):

      t0 = x0x1 + x2x3          t2 = x0x4 + x0x5 + x2x4
      t1 = x0x4 + x2x5          t3 = x0x2 + x1x4 + x3x5

  **MC = 6 and MC_q = 7.** The 6-gate circuit has three gates of degree 4 (§4). Obuchi's note
  says of its own scope that it "does not establish a separation for three or four outputs,
  minimality in the number of input variables, a separation for bilinear maps, or an unbounded
  multiplicative gap" [K, PROOF.md §8]. The first two of these four points are settled here:
* **[N] Minimality.** No counterexample exists in at most 5 variables, for any number of forms
  (all 274 orbits of spaces of forms in 3, 4, 5 variables; §5). No counterexample with 3 forms
  exists in 6 variables (§6). So a counterexample needs at least 6 variables, and with 6
  variables at least 4 forms; the example above is smallest in both senses.
* **[N] Bilinear maps with 6 inputs.** For every bilinear map F₂² × F₂⁴ → F₂ᵐ and
  F₂³ × F₂³ → F₂ᵐ (580 equivalence classes, every m), MC = MC_q (§7). A bilinear
  counterexample, if one exists, has at least 7 inputs. [C] open.
* **[R] Structure.** A circuit all of whose gates have degree ≤ 2 can be replaced by a
  quadratic circuit with the same number of AND gates (Lemma Q, Theorem A; §3; also proved,
  by hand, in Obuchi's note). So every counterexample has MC_q ≥ m + 2 (m = number of
  independent forms) and uses a gate of degree ≥ 3.
* **Open [C]:** three forms in 7 or more variables; any bilinear map; whether MC_q − MC is
  unbounded (§8).

## 1. Literature

**What was open.** [K] Boyar and Find, *Multiplicative complexity of vector valued Boolean
functions*, arXiv:1407.6169 (TCS 720, 2018); text read from the arXiv PDF.

* Section 1, paragraph "Related Results": "The structure of quadratic circuits has itself been
  studied by Mirwald and Schnorr (Mirwald and Schnorr, 1992). Among other things they show that
  for quadratic (n, 1)- and (n, 2)-functions, quadratic circuits are optimal. It is still not
  known whether this is true for (n, m)-functions in general."
* Section 4 "Open Problems": "Strassen (Strassen, 1973b) (see also Bürgisser et al. (1997),
  Proposition 14.1, p. 351) proved that for an infinite field, K, if the quadratic function
  F : Kⁿ → Kᵐ can be computed with M multiplications/divisions, then it can be computed in M
  multiplications by a quadratic circuit. However, it is unknown whether a similar result holds
  for finite fields and in particular for F2. Mirwald and Schnorr [...] showed that for
  quadratic (n, 1)- and (n, 2)-functions, quadratic circuits are optimal. It is still not known
  whether this is true for (n, m)-functions in general."
* Section 1.1 defines a circuit as *quadratic* "if it is both a ΣΠΣ circuit and an XOR-AND
  circuit. This is equivalent to saying that all gates in the circuit compute functions of
  degree at most 2." The two classes are not literally equal (the gate x1·(x3 + x1x2) computes
  x1x2 + x1x3 but takes an AND gate as input); they give the same complexity by Theorem A below.

**Mirwald and Schnorr**, *The multiplicative complexity of quadratic Boolean forms*, TCS
102(2), 1992, 307–328 (FOCS 1987). **I could not open this paper** (the publisher's page and a
repository search returned HTTP 403). Second-hand: [K] abstract of the FOCS version as shown by
a search engine: "We give a polynomial time algorithm which for quadratic boolean forms
f = ⊕ a_ij x_i x_j determines L(f) from the coefficients a_ij. [...] We also determine the
multiplicative complexity of pairs of quadratic boolean forms." [K] Obuchi's reference list
says the question whether L = L₁ for all sets of quadratic forms is posed in "§5, p. 325" of the
1992 paper; I have not seen that page.

**Results after 2018 that I found.**

* [K] Y. Obuchi, *Six AND Gates Beat Seven: A Counterexample to Quadratic-Circuit Optimality
  over F₂*, GitHub `ObuchiYuki/quadratic-mc-gap`, Zenodo DOI 10.5281/zenodo.24525440, "First
  published: 2026-11-25", "research note (not peer-reviewed, not formally verified)" in the
  README, while PROOF.md says "All four bounds are also machine-checked in Lean 4". I read
  README.md and PROOF.md; I did not open the Zenodo record, verify.py or the Lean files.
  Content: five forms q1..q5 in six variables; a 6-gate circuit whose gates g4, g5, g6 are
  cubic and share their cubic part; a 7-gate quadratic circuit; a proof without computer that 6
  quadratic gates do not suffice (PROOF.md §4) and that 5 unrestricted gates do not (§5); and
  the lemma that degree-≤2 circuits are no better than level-one circuits (§6).
  [N] Re-checked here: MC_q of their space is 7 (`mcq mcq 6 7,206,263,372e,30ae`), and their
  6-gate circuit is correct on all 64 inputs (`verify_generic.py`, `anf_check.py`).
  [N] Their example and ours are different objects: none of the 31 four-dimensional subspaces
  of their space has MC_q = 7 (28 have MC_q = 6, 3 have MC_q = 5), their circuit has one gate
  outside A + T (ours has two), and their high-degree gates are cubic (ours have degree 4).
* [K] G. Morse, *Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial
  Multiplication*, arXiv:2608.30238 (31 Aug 2026), read in full: MC of the product of two
  4-term binary polynomials is 9, equal to its quadratic complexity; "the general (n, m) case
  is open" (Introduction). So as of August 2026 no counterexample was known to that author.
* [K] B. Alhodali, G. Morse, arXiv:2611.15992 (11 Nov 2026), abstract only: the 3-bit low-half
  multiplier has MC 6.
* I found no other separation and no proof of equality for three forms. I searched for the
  phrases of the question and for multiplicative complexity of quadratic maps and S-boxes; this
  is not an exhaustive search of the S-box literature.

**Why Strassen's argument does not transfer** [R]. Over a field, for formal polynomials, the
degree-2 homogeneous part of a product L·R is L₀R₂ + L₁R₁ + L₂R₀, so only the product L₁R₁ of
the linear parts is new: that is the homogenisation step (it needs no divisions). For Boolean
*functions* the ring is F₂[x]/(x_i² − x_i), in which every element is idempotent; it has no
grading, and a product of monomials x_S·x_T = x_{S∪T} can have degree as low as
max(|S|, |T|). The degree-2 part of L·R then also receives terms from L₁·R₂, L₂·R₁ and L₂·R₂
(for example x0·(x0x4) = x0x4). The counterexamples use exactly this.

## 2. Model and elementary bounds

A = affine functions on F₂ⁿ; Q = functions of degree ≤ 2. For f ∈ Q, q(f) is its alternating
bilinear form (the set of monomials x_i x_j of f); q has kernel A, and q(ℓ·ℓ') = ℓ₀ ∧ ℓ'₀ for
affine ℓ, ℓ' with linear parts ℓ₀, ℓ'₀, a form of rank ≤ 2. R₂ denotes the forms of rank ≤ 2.

A circuit is a sequence of gates g_i = u_i·v_i with u_i, v_i ∈ S_{i−1} = span(A, g_1..g_{i−1});
it computes F if F ⊆ S_k (this is the model of `tools/mc222/README.md` §1 and of the Lean file
`research/mm/lean-mc222/MC222/Statement.lean`). In a *quadratic* circuit u_i, v_i ∈ A.

Both complexities depend only on the space T = q(span F) of forms, of dimension m, and are
invariant under GL_n(F₂) acting on the variables (translations act trivially on forms).

* MC_q(T) = least k with T ⊆ span of k elements of R₂ = least dimension of a space W ⊇ T
  spanned by rank-2 forms.
* [R] **Dimension bound.** MC(T) ≥ m (each gate raises dim S by at most one).
* [R] **Lemma R (restriction).** MC(T) ≥ 1 + min over planes P of linear forms of
  max over L ∈ P∖0 of MC(T|ker L). Proof in `tools/mcq/README.md`: the first gate a·b becomes
  affine on each of the hyperplanes a = 0, b = 0, a = b.
* [R] **Lemma G (greedy).** If g = u·v with u, v ∈ S lies in (S + T) ∖ S, then T is reachable
  from S with b gates iff it is reachable from S + ⟨g⟩ with b − 1. Proof in the same README.
* [N] The restriction bound alone is not tight: for T = {x0x1 + x2x3, x0x2} it gives 2, while
  MC = MC_q = 3. So it is used only as a filter, followed by exhaustive search.

## 3. Circuits of degree ≤ 2 are no better than quadratic circuits

> **Lemma Q** [R, with a finite check N]. Let u, v ∈ Q with u·v ∈ Q. Then
> q(uv) ∈ span(q(u), q(v)) + R₂.

The statement is unchanged if (u, v) is replaced by another pair spanning the same space
together with 1, since (u+1)v = uv + v and u(u+v) = uv + u.

*Proof.* Let ω = q(u), η = q(v). The degree-4 part of the ANF of uv is ω ∧ η in the exterior
algebra (two monomials of degree 2 give degree 4 only if disjoint), so ω ∧ η = 0.

*Fact.* If ω has rank ≥ 6 then ω ∧ η = 0 implies η ∈ {0, ω}; if ω = a∧b + c∧d has rank 4 then
η ∈ Λ²⟨a, b, c, d⟩. (Write η in a basis extending a symplectic basis of ω. A monomial x∧y of η
that is not one of the pairs of ω, or that involves a vector outside the support, is detected
by a pair a_l∧b_l of ω disjoint from it: the 4-monomial a_l b_l x y arises in ω∧η only from
that monomial. This needs three pairs in the first case and gives the claim about vectors
outside the support in the second. For η = Σ α_i a_i∧b_i the product is
Σ_{i<j} (α_i + α_j) a_i b_i a_j b_j, so all α_i are equal.)

Case 1: some element of span(ω, η) has rank ≥ 6; after a change of basis it is ω, and η = 0.
Then v is affine. If v is not constant, take coordinates with v = x_1 (or x_1 + 1) and write
u = x_1·ℓ + u' with u', ℓ free of x_1; then u·x_1 = x_1(ℓ + u') has degree ≤ 2 only if u' is
affine, and then q(u) has rank ≤ 2, a contradiction. So v is constant and the claim is trivial.

Case 2: all elements of span(ω, η) have rank ≤ 4. If the span has dimension ≤ 1 we may take
η = 0 and, as in Case 1, uv = x_1(ℓ + u') with ℓ + u' affine, so q(uv) ∈ R₂. If some element has
rank 4, take it as ω = a∧b + c∧d; by the Fact η ∈ Λ²⟨a,b,c,d⟩, so u and v are functions of the
linear forms a, b, c, d and of the linear parts of two affine functions: at most 6 linear
forms. If all three nonzero elements have rank 2, then ω = a∧b, η = a∧c, and u, v are
functions of at most 5 linear forms. In both cases u = U∘π, v = V∘π for a surjective linear
map π onto F₂ʳ, r ≤ 6, and degree, q and rank are compatible with π. So the lemma follows
from its truth for functions of at most 6 variables.

[N] *The check in 6 variables*, two implementations, both report 0 failures:
`mcq lemmaq 6` (u over the 6 Dickson normal forms, v over the kernel of v ↦ high part of uv),
and `lemma_q.py` (n = 3, 4, 5: all pairs (u, v) with no normal form; 8320 and 194 560 pairs with
deg(uv) ≤ 2 for n = 3, 4; n = 6: 6 normal forms × all 2²² functions v, 8328 pairs with deg(uv) ≤ 2, rank by
Plücker relations). Both find the same 3880 pairs with q(uv) ∉ span(q(u), q(v)). ∎

[K] Obuchi's PROOF.md §6 proves the same lemma without computer (reduction to 4 variables and a
count of the four fibres of (p, q)). Either proof serves.

> **Theorem A** [R]. If a circuit with k AND gates has all gate functions of degree ≤ 2, then
> all its functions lie in A + span(r_1, …, r_k) for k products r_i of affine functions. Hence
> the outputs have a quadratic circuit with at most k AND gates.

*Proof.* Induction on the gates: g = uv with u, v ∈ S_{i−1} ⊆ Q and g ∈ Q; by Lemma Q,
g ∈ S_{i−1} + ⟨ℓℓ'⟩ for some affine ℓ, ℓ'. ∎

Consequences [R]:

1. If MC(T) = m then MC_q(T) = m (all gates lie in A + T). So **MC_q(T) ≤ m + 1 implies
   MC = MC_q**.
2. A counterexample has MC_q ≥ m + 2, MC ≥ m + 1, and every optimal circuit for it has a gate
   outside A + T ("helper") of degree ≥ 3.
3. Boyar–Find's two descriptions of quadratic circuits define the same complexity.

[K] One helper can suffice: Obuchi's example has m = 5, MC = 6. [N] In ours m = 4, MC = 6, and
one helper does not suffice (5 gates are refuted).

## 4. The four-form counterexample

Variables x0..x5. Targets t0..t3 as in §0. Put

    q = t1 = x0x4 + x2x5,        p = t1 + t2 = x0x5 + x2x4 + x2x5.

**The circuit** [N, and checkable by hand]:

    g0 = x0 (x2 + x4)
    g1 = (x0 + x2)(x0 + x4 + x5)             q = g0 + g2,   p = x0 + g0 + g1
    g2 = x2 (x0 + x5)
    g3 = (x0 + x3 + x4 + p)(x1 + q)
    g4 = (x3 + p)(x1 + x2 + x5 + q)
    g5 = (x3 + x4 + p)(x1 + x2 + q)

    t0 = g0 + g2 + g3 + g5      t1 = g0 + g2      t2 = x0 + g1 + g2      t3 = x0 + g1 + g4 + g5

**Why it works** [R]. For affine u, v, λ, μ and any functions p, q,

    (u + λ + p)(v + μ + q) + (u + p)(v + q) = λμ + λv + μu + (λq + μp).            (★)

So two gates of the shape (affine + p)(affine + q) differ by a function of degree ≤ 2 as soon
as λq + μp has degree ≤ 2. For the p, q above, using x² = x:

    x0·q + x2·p = x0x4 + x0x2x5 + x0x2x5 + x2x4 + x2x5 = x0x4 + x2x4 + x2x5,
    x4·q + x5·p = x0x4 + x2x4x5 + x0x5 + x2x4x5 + x2x5 = x0x4 + x0x5 + x2x5.

With base gate g5 (u = x3 + x4, v = x1 + x2): g3 is the shift (λ, μ) = (x0, x2) and g4 the
shift (λ, μ) = (x4, x5). By (★), g3 + g5 = t0 + t1 and g4 + g5 = t3 + t2 + g2. (Expanded:
g3 + g5 = x0x2 + x0(x1+x2) + x2(x3+x4) + x0x4 + x2x4 + x2x5 = x0x1 + x2x3 + x0x4 + x2x5.)
The pair (q, p) is the pair of coordinates of the product (x0 + x2·w)(x4 + x5·w) in
F₄ = F₂[w]/(w² + w + 1); the two collapsing pairs are the two factors. The gates g3, g4, g5
have the common part pq + (cubic terms) of degree 4.

**Verification** [N]:

| claim | how checked |
|---|---|
| the circuit computes t0..t3 | (a) `verify_generic.py results/cex_circuit.txt`: all 64 inputs, an evaluator that shares no code with the search; (b) `anf_check.py`: symbolic expansion modulo x² = x, outputs equal the targets as polynomials; (c) `cex_check.py`: self-contained, no imports; (d) the coordinator's separate script `research/mm/quadratic/lead_check.py` (not written by me) |
| MC_q ≥ 7 | four independent ways: (a) Rust `mcq mcq 6 2082,808,418,201` (all sets of ≤ 2 rank-2 forms r₁, r₂; rank by Gaussian elimination); (b) `check_mcq.py` (all subspaces H of a complement, dim H ≤ 2; rank by Plücker relations); (c) `cex_check.py` (pure Python, rank-2 forms obtained by multiplying out all pairs of linear forms; all 211 505 six-dimensional spaces T + ⟨r₁, r₂⟩; a negative test on a modified space finds 1632 spanning spaces); (d) SAT: the CNF "a quadratic circuit with 6 gates exists, the two gates outside A + T first" is UNSAT, LRAT proof (1.31 GB) VERIFIED by `lrat-check`; hashes in `tools/mcq/results/cex_quadratic6_unsat.txt` |
| MC_q ≤ 7 | explicit 7 products, printed and checked on all inputs by `cex_check.py` |
| MC ≥ 6 | SAT: the 5 cubes for "5 gates, one helper" (Lemma H of `tools/mc222/README.md`) are UNSAT with VERIFIED LRAT proofs, `results/cex_k5_unsat.tsv` (its column `MCq` holds 6 = k + 1, an artefact of the runner); also Rust search; also Lemma R with the 5-variable theorem |

**A more structured certificate of MC_q ≥ 7** [N]. T contains no form of rank 2. Of the 2047
nonzero cosets of T, 591 contain rank-2 forms: 541 contain exactly one, 40 exactly two, 10
exactly three (in each case linearly independent). A 6-dimensional W ⊇ T is the union of T and
three cosets c₁, c₂, c₁ + c₂; the rank-2 forms of W span at most e₁ + e₂ + e₃ dimensions, where
e_i is the number of rank-2 forms in the coset. So W can be spanned only if (e₁, e₂, e₃) is
(3,3,·), (3,2,1), (3,2,2), (2,2,2) or larger, and only the 50 cosets with e ≥ 2 matter. The
lines with e-sum ≥ 6 that occur are of types (3,2,2), (3,3,1) and (3,3,3), and their rank-2
forms span 5, 4 and 4 dimensions. I did not find a proof without enumeration; [K] Obuchi has
one for his example (PROOF.md §4), based on a block structure that our space does not have.

**Limits of the mechanism** [R]. Let Λ(q, p) = {(λ, μ) affine : deg(λq + μp) ≤ 2}. If Λ(q, p)
contains three pairs (y_i, z_i) whose six linear forms are independent, then q and p are
affine: in coordinates containing the y_i, z_i, a cubic monomial y_i·m (m a monomial of q not
containing y_i) can cancel only against z_i·m' with m' a monomial of p, which forces z_i ∈ m;
so every quadratic monomial of q contains y_i or z_i for i = 1, 2, 3, which is impossible.
So gates (affine + p)(affine + q) with one fixed pair (q, p) serve at most two independent
shift directions of this kind. In particular this shape does not give ⟨1,2,n⟩ (n inner
products with a common vector) in fewer than 2n gates for n ≥ 3; it says nothing about other
shapes.

**The family behind the example** [N] (`family_f4.py`, `results/family_f4_census.md`). Keep q, p
as above. Λ(q, p) contains the 4-dimensional space L spanned by (x0, x2), (x2, x0+x2),
(x4, x5), (x5, x4+x5). The three products that compute q and p span a third form r modulo
span(q, p) (in §4, r = g2); there are 10 possible cosets r + span(q, p). Take a base gate
(x3 + ρ + p)(x1 + σ + q) with ρ, σ ∈ span(x0, x2, x4, x5), two shifts (λ_i, μ_i) ∈ L, the
differences F_i given by (★), and T = span{q, p, F_1 + e_1 r, F_2 + e_2 r} with
(e_1, e_2) ≠ (0, 0). Each such T has a 6-gate circuit by construction. There are 6480 distinct
4-dimensional spaces of this kind; 960 of them have MC_q = 7 (the others 6). All those tested
have the rank distribution of the example (7 forms of rank 4, 8 of rank 6), consistent with a
single orbit, which was not proved. Without the bonus form (e_1 = e_2 = 0) no member has
MC_q > 6 (`results/family_f4_bases.md`): the saving needs the third product of the F₄
multiplication to be used a second time.

## 5. No counterexample in at most 5 variables

> **Theorem 5** [N]. For every space T of quadratic forms in n ≤ 5 variables, MC(T) = MC_q(T).

Orbits of m-dimensional spaces of alternating forms under GL_n(F₂) (number of orbits):

| n \ m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | total |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 1 | 1 | 1 | | | | | | | | 3 |
| 4 | 2 | 4 | 6 | 4 | 2 | 1 | | | | | 19 |
| 5 | 2 | 6 | 22 | 57 | 77 | 57 | 22 | 6 | 2 | 1 | 252 |

Defect MC_q − m, n = 5 (number of orbits): m = 3: 6 / 15 / 1 with defect 0 / 1 / 2;
m = 4: 15 / 41 / 1; m = 5: 28 / 47 / 2; m = 6: 36 / 21 / 0; m = 7: 19 / 3 / 0; m ≥ 8: all 0.
The largest values of MC_q are 5, 6, 7, 7, 8 for m = 3..7. For n = 4 the defect is at most 1.
The unique orbit with n = 5, m = 3, MC_q = 5 is {x1x2 + x3x4, x0x4 + x2x3, x0x2 + x0x4 + x1x4}.

How each orbit is settled, and how that was verified:

1. *Orbit list.* `mcq orbits n m` visits every subspace and asserts that the orbit sizes add up
   to the Gaussian binomial. Independent recount (`orbits_check.py`: other enumeration, other
   generators) for n = 4, m ≤ 3 and n = 5, m ≤ 3: same sizes. For 2m > N the list is obtained
   by duality; for n = 5, m = 6 the direct enumeration gives the same 57 sizes and the same
   MC_q histogram.
2. *MC_q.* Rust (`Solver::mcq`) and Python (`check_mcq.py`, different algorithm, different
   rank test) agree on all 274 orbits, and so do the two computations of the restriction bound.
3. *MC ≥ MC_q.* Three routes, all of which give the same verdict:
   (a) by theory: defect 0 is trivial, defect 1 is Theorem A; only the four orbits of defect 2
   need a computation;
   (b) Rust exhaustive search for a circuit with MC_q − 1 gates, for every orbit not closed by
   Lemma R (non-greedy and, repeated, greedy): none found;
   (c) SAT, independent of (a) and of Lemma R: for every orbit with MC_q > m, all cubes of the
   CNF "a circuit with MC_q − 1 gates exists" (encoder of `tools/mc222/gen_cnf.py`, Lemma H, no
   first gate fixed, no induction hypothesis) are UNSAT with LRAT proofs VERIFIED by
   `lrat-check`: 5 cubes for n ≤ 4, 153 cubes for n = 5 (597 s solving, 74 s checking, 2.45 GB
   of proofs, deleted; sha256 of every CNF and proof in `results/sat_n3_n4.tsv`,
   `results/sat_n5.tsv`).

Trust base of route (c): the orbit lists, an upper bound MC_q ≤ q for each representative
(any correct value suffices: if the CNF for q − 1 gates is UNSAT then q ≤ MC ≤ MC_q ≤ q), the
encoder, Lemma H, and `lrat-check`.

## 6. Three and four forms in 6 variables

The 3- and 4-dimensional spaces in 6 variables (N = 15) are too many to enumerate, so covering
sets were built from the 14 orbits of 2-dimensional spaces (exhaustive over 178 940 587
subspaces) and stabiliser elements; soundness of the covering is explained in
`tools/mcq/README.md` and `src/stab.rs`. The sets have 169 spaces (m = 3) and 11 089 spaces
(m = 4); these are upper bounds for the numbers of orbits.

> **Theorem 6** [N]. For every 3-dimensional space T of quadratic forms in 6 variables,
> MC(T) = MC_q(T). Together with Theorem 5 and [K] Mirwald–Schnorr for m ≤ 2: a set of three
> quadratic forms with MC < MC_q, if there is one, has at least 7 variables.

m = 3, the 169 covering spaces: MC_q − 3 = 0 / 1 / 2 / 3 for 7 / 46 / 107 / 9 of them; the
largest MC_q is 6.

* 168 spaces: Lemma R or Rust exhaustive search (non-greedy) for MC_q − 1 gates
  (`results/scan_n6_m3.tsv`); the hardest searches visit about 1.6 million states.
* The last space, {x2x4, x0x1 + x2x5 + x3x4, x0x5 + x1x2 + x1x4 + x2x3} (MC_q = 6, restriction
  bound 4): the Rust search did not finish (stopped after 35 and 30 minutes in two modes). It
  is settled by SAT instead: by Lemma G the first gate may be taken to be x2·x4, and the 6
  cubes for 5 gates with helper positions among gates 1..4 are UNSAT with VERIFIED LRAT proofs
  (12 s in total; `results/sat_n6_m3_last_orbit.tsv`).
* SAT cross-check for the other 115 spaces of defect ≥ 2 (no first gate fixed, no induction):
  508 cubes, all UNSAT with VERIFIED LRAT proofs (550 s solving, 2.9 GB of proofs, deleted;
  `results/sat_n6_m3.tsv`).
* `check_mcq.py` recomputes MC_q and the restriction bound of all 169 spaces (and of all
  11 089 spaces for m = 4, and of the bilinear tables): no disagreement.

m = 4, the 11 089 covering spaces (`results/scan_n6_m4.tsv.gz`): MC_q = 4 / 5 / 6 / 7 for
56 / 1588 / 9227 / 218 of them.

* [N] 10 871 spaces (all with MC_q ≤ 6): MC = MC_q, by Lemma R or exhaustive search.
* [N] 1 space with MC_q = 7 and a 6-gate circuit: the counterexample of §4 (the search found it
  as 46a9,26a8,17c3,e95; §4 uses a sparse member of the same orbit, for which everything was
  recomputed).
* 217 spaces with MC_q = 7 and restriction bound 5 or 6 were not decided by the exhaustive
  search within 300 000 states each; neither the unrestricted search nor SAT is fast enough to
  finish them all here (one instance takes more than 12 minutes of search, or several SAT cubes
  of more than 4 minutes). An incomplete "finder" (`--finder`: the last gate outside A + T must
  be followed at once by a gate that does not use it, as in §4 and in Obuchi's circuit) found
  the known counterexample in 3 seconds and nothing in the 217 others
  (`results/scan_n6_m4_finder.tsv`). For these 217 spaces only 6 ≤ MC ≤ 7 is proved (5 ≤ MC
  for the 9 with restriction bound 5). So the number of orbits of 4-form counterexamples in 6
  variables is at least 1 and not determined.

The statement "with 6 variables at least 4 forms are needed" does not depend on the undecided
spaces.

## 7. Bilinear maps with six inputs, and structured families

[N] All bilinear maps F₂ᵃ × F₂ᵇ → F₂ᵐ with (a, b) = (2, 4) and (3, 3), as m-dimensional spaces
of a×b matrices up to GL_a × GL_b (and transposition for a = b): 85 and 495 classes
(2×4: 2, 8, 17, 30, 17, 8, 2, 1 for m = 1..8; 3×3: 3, 14, 68, 162, 162, 68, 14, 3, 1 for
m = 1..9). For every class MC = MC_q (`results/scan_bilin_2x4.tsv`, `results/scan_bilin_3x3.tsv`;
Lemma R or greedy exhaustive search; no SAT cross-check). The format (1, 5) is trivial (common
linear factor, MC = m). Here MC_q is the quadratic complexity, which can be smaller than the
bilinear rank. So there is no bilinear counterexample with 6 inputs. ⟨1,2,4⟩, ⟨1,3,3⟩ and
⟨2,2,3⟩ have 10 to 12 inputs and are outside the range of these tools.

[N] Structured families in n ≤ 6 variables (`families.py`; search over all first gates, no
induction): in every case no circuit with MC_q − 1 gates exists.

| family | n | m | MC = MC_q |
|---|---|---|---|
| multiplication in F₄ / F₈ | 4 / 6 | 2 / 3 | 3 / 6 |
| polynomial product, 2×2, 2×3, 3×3, 2×4 terms | 4, 5, 6, 6 | 3, 4, 5, 5 | 3, 5, 6, 6 |
| x ↦ x³ on F₈, F₁₆, F₃₂, F₆₄ | 3, 4, 5, 6 | 3, 4, 5, 6 | 3, 4, 7, 8 |
| x ↦ x⁵ on F₃₂, F₆₄ | 5, 6 | 5, 6 | 7, 8 |
| 2×2 matrix squaring | 4 | 3 | 3 |
| product of two symmetric 2×2 matrices | 6 | 4 | 6 |
| square of a symmetric 3×3 matrix (off-diagonal part) | 6 | 3 | 4 |
| ⟨2,2,1⟩, ⟨1,2,2⟩ | 6 | 2 | 4 |
| x0·x1, …, x0·x5 (common factor); all x_i x_j; cyclic x_i x_{i+1} | 6; 4; 5, 6 | 5; 6; 5, 6 | = m |
| F₄ multiplication and an independent product | 6 | 3 | 4 |

[R] A set of forms with a common linear factor, ℓ·h_1, …, ℓ·h_m, has MC = MC_q = m by the
dimension bound. Multiplication in F₁₆ (8 inputs, bilinear rank 9 in the literature, not
re-derived here) was not attempted: the tools handle MC_q only for n ≤ 6.

## 8. Open questions

* [C] Is MC = MC_q for every set of **three** quadratic forms? True for n ≤ 6 (Theorem 6).
* [C] Is MC = MC_q (or MC = bilinear rank) for every **bilinear** map? True for 6 inputs (§7).
  The mechanism (★) with a single pair (q, p) cannot serve three independent columns (§4).
* [C] Is MC_q − MC **unbounded**? Direct sums of r copies of the example have MC ≤ 6r, but
  MC_q of a direct sum is only known to be ≥ 7 + 4(r − 1) (projection onto one copy), and
  additivity of MC_q is not known. A candidate family with shared (q, p) and r fresh pairs of
  variables contains the matrix product ⟨r,2,2⟩ in its bilinear part, whose *quadratic*
  complexity is at most 3r + 2 by Winograd's identity
  a₁b₁ + a₂b₂ = (a₁ + b₂)(a₂ + b₁) + a₁a₂ + b₁b₂, so it gives at most a bounded gain. Indeed (★)
  with p = q = 0 is Winograd's identity; the counterexample is a twisted form of it.
* A conjecture I had formed from the data for n ≤ 5 and m ≤ 4, that a single gate outside
  A + T never helps, is false: [K] Obuchi's example has MC = m + 1 (m = 5, n = 6). [N] It does
  hold for n ≤ 5 and for m ≤ 3, n = 6.
* The 217 undecided 4-dimensional spaces of §6.

## 9. What was and was not verified, in one place

| statement | first computation | independent check |
|---|---|---|
| Lemma Q in ≤ 6 variables | `mcq lemmaq` | `lemma_q.py`; hand proof in Obuchi's note |
| orbit lists n ≤ 5 | `mcq orbits` (sizes add up) | `orbits_check.py` for m ≤ 3; duality checked for n = 5, m = 6 |
| MC_q and restriction bound, every table | Rust | `check_mcq.py`, all rows of all tables |
| MC = MC_q, n ≤ 5 | Rust search (plain, and greedy) | SAT + LRAT, 158 cubes, no induction |
| MC = MC_q, n = 6, m = 3 | Rust search, 168 of 169 spaces | SAT + LRAT: 508 cubes for 115 of the 116 spaces of defect ≥ 2, and 6 cubes (first gate fixed by Lemma G) for the remaining space, which the search did not finish; the 53 spaces of defect ≤ 1 need none (Theorem A) |
| covering sets for n = 6 | `mcq reps6` | none (soundness argued in `src/stab.rs`; the 14 orbits of 2-spaces add up to the Gaussian binomial) |
| n = 6, m = 4: 10 871 spaces with MC = MC_q | Rust search | none for the search verdicts |
| counterexample: circuit | search | three evaluators and the coordinator's script |
| counterexample: MC_q = 7, MC = 6 | Rust | Python (two programs), SAT + LRAT for both lower bounds |
| bilinear 2×4, 3×3 | Rust greedy search | none for the search verdicts |

Not done: the 217 undecided spaces; SAT for m = 4 and for the bilinear scans; more than 6
variables; ⟨1,2,4⟩ and larger formats; a proof of MC_q ≥ 7 without enumeration; reading
Mirwald–Schnorr's paper.

## 10. What a Lean formalisation would need

The existing development `research/mm/lean-mc222` (MC of 2×2 matrix multiplication is 7) has
the right shape: `Fn := Pt → ZMod 2`, spans `S g j`, `IsCircuit`, `HasCircuit k`, truth tables
as bit vectors, cubes closed by `bv_decide`. For the four-form example:

1. *Statement.* The same definitions with `Fin 6` and `BitVec 64`; add
   `HasQuadCircuit k` (each factor in the span of 1 and the inputs).
2. *MC ≤ 6 and MC_q ≤ 7.* Two explicit gate lists; `decide` or `bv_decide` on 64-bit tables.
3. *MC ≥ 6.* Five cubes "5 gates, helper position h" with no first gate fixed; CaDiCaL needs
   about 1 s in total, so `bv_decide` should manage. The helper lemma can be taken from
   `MC222/Helpers.lean` (it is stated there for any circuit; only the dimensions 4 and 5
   change), the normal form from `Normal.lean`.
4. *MC_q ≥ 7.* The single SAT instance took 6 minutes and a 1.3 GB proof, too large for
   `bv_decide` as it stands. Options: (i) split by the first helper product r₁ up to the
   stabiliser of T, giving many small instances; (ii) formalise the linear-algebra statement
   directly (651 rank-2 forms, 591 cosets, the finite table of §4) with `decide` over
   `BitVec 15`; (iii) find a structural proof like Obuchi's §4. Option (ii) is the most direct.
5. *Lemma Q / Theorem A.* Either Obuchi's hand proof or the reduction of §3 plus a finite check
   in 6 variables (8328 pairs after normal forms, but the normal-form step would have to be
   formalised; the hand proof avoids this).
6. *Theorems 5 and 6* are classification statements. A formal proof needs the orbit covering
   (every subspace is equivalent to a listed one), which for n = 5 involves up to 10⁸ subspaces
   per dimension; a certificate-based route (an explicit group element for each subspace) is
   too large. A realistic first target is n = 4 (19 orbits, 1395 subspaces at most per
   dimension), or Theorem 5 restricted to m = 3 (22 orbits, 6 347 715 subspaces).

[K] Obuchi's note states that its four bounds are machine-checked in Lean 4 with Mathlib; I did
not inspect that development.

## 11. Reproducing

`tools/mcq/run_all.sh` rebuilds and re-runs everything that takes minutes (Lemma Q, all scans
for n ≤ 5 with both implementations, the counterexample checks, families, bilinear scans) and
prints the commands for the long runs (SAT with proofs, n = 6). The one-line check of the
counterexample is `python3 tools/mcq/cex_check.py`.
