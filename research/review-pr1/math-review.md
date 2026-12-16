# Referee report: PR #1 (xennygrimmato/math, author joshsymonds), mathematical argument

Date: 16 Dec 2026. Scope: the note `research/engine2-grid33-euclidean.md` (331 lines) and the 5-line addition to
`research/engine2-decorrelated.md` in the PR head tree; the PR title and description; the OpenAI manuscript
"Euclidean geometry in the asymptotic spectrum of tensors". The Lean build is reviewed separately; Lean files were
only read here to see what is formalised. The PR's Python script was not run.

**Source version.** The PDF at the cited URL (sha256 `c47ed2b5…abce239`, 87 pages) is the *community revision dated
10 December 2026*, not the 24 November text that the PR and `Prices.lean` ("§1–2 of the November 24 preprint") cite.
In this revision Theorem 1.1 is on p. 2, Theorem 4.1 on p. 17 and Corollary 6.2 on p. 30, as the PR says. I cannot
check whether the 24 November wording differed.

## Verdict in one paragraph

The reduction from Conjecture 8.1 to the two-cut quantity P₂(N) is correct and is the same reduction §8.4 already
uses (P₂ is exactly the left side of `Grid33.rankSum_ge`). The Euclidean-price argument is a correct and fairly
direct application of Theorem 1.1 together with the sum bound (2.3) and the hub factorisation from the proofs of
Lemma 4.2 and Corollary 6.2. Every elementary step checks. The numbers in the note's tables are correct to every
printed digit and are rounded in the safe direction. The threshold 485,200,000 is valid, with a slight margin; the
certificate alone gives about 484.9 million. **But nothing beyond N⁸ is proved unconditionally.** Every lower bound
above N⁸ rests on Theorem 1.1 of an unrefereed AI-generated manuscript. That theorem in turn rests on Theorem 1.2,
the existence of spectral flats over every field, which the manuscript proves by a contradiction argument spanning
Sections 7–16. The claimed Lean derivation of the price rules is in two external repositories that nobody here has
built. The title's "Prove … over every field" therefore overstates what is established. "A conditional proof of
Conjecture 8.1 for N ≥ 485,200,000, assuming Theorem 1.1 of [OpenAI]" would be accurate.

---

## 1. Model match: Conjecture 8.1 → P₂(N)

**Definitions (trusted, §8.1).** A row-network is a triangle network on the rows with bonds (d_ab, d_ac, d_bc) and
cost c = Σ log₂ d = log₂(d_ab·d_ac·d_bc). So 2^c = d_ab·d_ac·d_bc. Its (c | ab) cut has rank at most d_ac·d_bc.
In `DecorrelatedGrid33.lean`, `Srow` is the set of legs at nodes in row index 2 (row c) and `Scol` the set of legs
at nodes in column index 2 (column 3). These are exactly the PR's cuts r and s.

**P₂ ≤ S.** For a row term, r(T) = rk flat_Srow(T) ≤ d_ac·d_bc ≤ d_ab·d_ac·d_bc = 2^c, since d_ab ≥ 1 (a zero bond
gives T = 0). The same holds for columns with s. So Σ_t min(r,s) ≤ Σ_t 2^{c_t} = S. This is exactly the step §8.4
uses to read `rankSum_ge` as S ≥ N⁸ ("a row-network has rank(flat Srow) ≤ d_ac d_bc ≤ 2^{cost}"). The phrase
"counting each bond once" matches §8.1. The step is robust anyway: a convention that counted bonds twice would only
make 2^c larger.

**Strength of the model.** The PR uses only "each term is a row term with r ≤ 2^c or a column term with s ≤ 2^c". This
is a *relaxation* of Conjecture 8.1: every admissible family for the conjecture is admissible here, and nothing
stronger is assumed. Any number of summands, any field, any N. The Lean `Net` structure (Model.lean) relaxes further:
tables see the whole bond state, and the two rows on one side may share their legs. So the lower bound is stated for
a superset of the conjecture's model, which is the safe direction. **Answer to the author's question: yes. The
comparison captures the full model of §8.7, and the lower bound is for a weaker hypothesis.** The converse does not
hold: the upper bound for P₂ in §4 below says nothing about networks, and the note says so.

**The two expressions for P₂ agree.** (≤) Given G = Σ T_i, put R = Σ_{r(T_i) ≤ s(T_i)} T_i and C = the rest. Rank
subadditivity gives r(R) + s(C) ≤ Σ min. (≥) The pair (R, C) is itself a two-term list, and
min(r(R), s(R)) + min(r(C), s(C)) ≤ r(R) + s(C). Correct. The Lean lemma `Grid33.TwoCuts.group` is exactly the
(≤) direction.

**Edge table and the 16-wire reduction.** I enumerated the 18 edges of K₃×K₃ with the sign convention (first sign −
iff row c, second sign − iff column 3). The counts are 4, 4, 4, 4, 2, and the "cuts crossed" column is right. The
Lean lemma `bundles` checks the same thing. Both wires that cross neither cut, (a1)–(b2) and (a2)–(b1), have all four
ends on the ++ side of *both* cuts. Fixing those four legs to one label o selects rows of both flattenings, so ranks
do not increase and G restricts to G_red. Conversely, G = G_red ⊗ I₂, where the I₂ factor lies entirely on one side
of each cut, so each flattening is tensored with a rank-1 vector. Hence P₂(G) = P₂(G_red) exactly, as claimed. The
lower bound only needs P₂(G_red) ≤ P₂(G).

## 2. The Euclidean-price step

What the paper provides (p. 2): **Theorem 1.1.** (1) H(Δ_S(q)) = W(S) log₂ q; in particular a wire of dimension q
between u and v costs ‖u−v‖ log₂ q. (2) "For each finite set S ⊂ K of positive diameter there is a spectral point
F_S such that H(T;x) = W(S) log₂ F_S(T) for every tensor placed in S … group the indices at each site and adjoin a
one-dimensional factor at each unused site. Compatibility means that enlarging S leaves H(T;x) unchanged." §2.1
defines a spectral point as monotone under restriction, multiplicative under ⊗, additive under ⊕ ("a direct sum
places the two tensors in separate blocks at every site"), with F(0) = 0 and F(1) = 1. Eq. (2.3), p. 10: for
constructions with the same output spaces on S, "Their auxiliary sites may differ", and
H(Σ T_i) ≤ W(S) log₂ Σ 2^{H(T_i)/W(S)}.

Step-by-step (categories: (i) correct application of a stated result; (ii) elementary and correct; (iii) gap; (iv) error):

| Step | Status | Comment |
|---|---|---|
| Place the 32 wire ends independently; H(G_red) = Tλ | (i) | Thm 1.1(1) for each wire of dimension N, plus multiplicativity of F_S and compatibility. Coincident ends of parallel wires are fine (4 wires of dim N = 1 wire of dim N⁴). |
| Hubs: wire of dim r between row hubs at distance 2, price 2 log₂ r | (i) | Thm 1.1(1) with q = r. |
| Identity of dim N from each hub to each terminal, then contract at the hubs; output = R at the terminals | (i)/(ii) | This is the construction in the proof of Lemma 4.2 (p. 21): "give each terminal an identity wire of its dimension to the center on its side, and join the centers by a wire of the factorization size. Contracting … produces the tensor by local restriction, with trivial output at both centers." Contraction at a site is a local linear map. |
| H(R) ≤ 2 log₂ r + Mλ, same for C, with different hubs | (i) | Monotonicity and multiplicativity on terminals ∪ hubs, then compatibility to drop the hubs. (2.3) explicitly allows different auxiliary sites. Zero groups: F(0) = 0, so they contribute r^p = 0. Fine. |
| W = normalized mean width, "half the perimeter of its convex hull" in the plane | (i) | The paper says so on p. 2: "For planar sites whose convex hull is a polygon this value per bit is half the hull's perimeter". The abstract says the same for triangles. Check: √(2π)·E max⟨g,s⟩ = (π/2)·(mean projection length) = P_hull/2. |
| W ≥ 2 because the diameter is ≥ 2 | (ii) | W ≥ diam (monotone; a segment has W equal to its length; also (2.1) diam ≤ δ). The diameters are 13.94 and 13.97. |
| "On these sites 2^{H/W} adds on direct sums" | (i) | This is literally Thm 1.1(2) plus the definition of a spectral point on the terminal set S. It is not a statement "for arbitrary placements" with a fixed W: the exponent is 1/W(S) for the actual terminal set S, which is how the note uses it. |
| R+C is a local restriction of R⊕C, so 2^{Tλ/W} ≤ 2^{H(R)/W} + 2^{H(C)/W} | (i) | This is (2.3) with two terms. R and C have identical placements on S. |
| ⇒ 2^{(T−M)λ/W} ≤ r^p + s^p, p = 2/W | (ii) | Divide by 2^{Mλ/W}. |
| r^p + s^p ≤ 2((r+s)/2)^p for 0 < p ≤ 1 | (ii) | Concavity of x^p (power-mean inequality). p ≤ 1 by W ≥ 2. |
| Inequality (1): log₂ P₂ ≥ (T−M)λ/2 − (W/2 − 1) | (ii) | Take logs and multiply by W/2: (T−M)λ/2 ≤ W/2 + log₂(r+s) − 1. Correct. |
| W ≤ P/2 for the closed tour, so W/2 may be replaced by P/4 | (ii) | Correct. The hull perimeter is at most the length of any closed curve through the sites, or the projection argument the note gives. The right side of (1) decreases in W, so an upper bound on W is the right direction. Lean (`Shadow`, `tourShadow`, `combine`) uses the equivalent form F^{1/b} subadditive for W ≤ 2b, with b = P/4 ≥ 1. |

**No gaps or errors in the derivation given Theorem 1.1.** The argument is a finite, explicit version of the proof
of Corollary 6.2 (p. 30: centres ±εz±, factorisation through centres, then "(2.3) adds at most the binary diagonal
price of the four fixed terminal sites"). The "moving centers" attribution is accurate. Two features go beyond
Cor 6.2 and are correct. First, grouping all summands by their cheaper cut means only *one* binary addition is
priced, so the number of summands never enters. Second, the factor 2 is saved by the concavity step instead of
max(r,s) ≤ r+s.

Only items 1 and 2 of Theorem 1.1, on a *planar* set, are used. So the needed input is a spectral Euclidean plane
over every field, together with the mean-width law (Thm 5.3) on it. In the paper the existence of any flat of
dimension ≥ 2 over every field is Theorem 1.2, proved by contradiction in Sections 7–16 ("Assume there is a largest
flat …"). I saw no separate shortcut for dimension 2.

**Consequence for our own document (my analysis).** If Theorem 1.1 holds, this argument uses *only* the two
flattening ranks rk_Srow and rk_Scol of each term. It never uses the three-bond structure. That contradicts the
sentence in §8.7 that a proof "has to use that a row-network's three cuts are produced by one triple of bonds". It
is consistent with §8.2, because inequality (1) is not a flattening inequality of the form N^{|E(M)|} ≤ Σ bounds:
the tailored profile of §8.2 has Σ min(r,s) = O(N⁸), and the PR shows actual tensors cannot realise it. It also falls
outside the §8.3 family. §8.3 assumes each row is inside a fixed party and charges a full factor N for each
straddling leg. Here the parties are the auxiliary hubs, and a leg moved a distance d costs only N^{d/W}. So the
"best conceivable loss N^μ" claim in §8.3(i) does not cover continuous Euclidean placements. §8.3 and §8.7 should be
qualified whatever the fate of this PR.

## 3. Numerics (independent recomputation)

Script: `/tmp/claude-0/-home-user/203603f9-2e73-5176-8be9-30554548bda1/scratchpad/pr1-math/work/num.py`, using
40-digit decimals from the coordinates in the note's table.

**Reconstructing which end goes where.** The note says "For the first four rows of the edge table, place the
endpoints at the following pairs of sites in order: (0,4), (6,2), (7,3), (1,5)". I read "in order" as the order of
the table's "Ends" column:

| Wires | End A at site | End B at site |
|---|---|---|
| −− to ++ | −− at 0 | ++ at 4 |
| −+ to +− | −+ at 6 | +− at 2 |
| −+ to ++ | −+ at 7 | ++ at 3 |
| +− to ++ | +− at 1 | ++ at 5 |

The hubs are (∓1, z) for the row orientation by the first sign (− ↦ (−1, z)) and (z, ∓1) for the column orientation
by the second sign. The geometry confirms this reading: site 0 lies deep in the (−,−) quadrant, site 6 at
(x<0, y>0), and so on. So does the Lean `terminal`/`hub` definition in `Grid33TwoCuts.lean` and the `site` map in
`Polygon.lean`. The placement is symmetric under (x,y) ↦ (y,x), which swaps the orientations, so the row and column
travel totals are equal and M is not ambiguous. The one textual ambiguity is whether "in order" could mean the
reverse end order. It is excluded by the coordinates: with ends reversed the bound would be far worse.

| Quantity | z = 0.876 (computed) | Note | z = 0.875 (computed) | Note |
|---|---|---|---|---|
| squared lengths | 190.320050, 194.320898, 70.764880 (×2) | √190.32005, √194.320898, √70.76488 | 190.1250, 195.2288, 71.070525 (×2) | – |
| T (16 wires) | 178.2397167275665 | lower bound 178.2397167272 ✓ | 178.4867179038678 | lower bound 178.486708 ✓ |
| M (32 ends; row = col) | 159.5886757965208 | upper bound 159.588675798 ✓ | 159.8343660103561 | upper bound 159.834388 ✓ |
| P (tour 0→…→7→0) | 41.56903325360 | – | 41.64817464345 | – |
| P/4 | 10.39225831340 | upper bound 10.39226 ✓ | 10.41204366086 | upper bound 10.4120445 ✓ |
| slope (T−M)/2 | 9.3255204655 (from the printed bounds: 9.3255204646) | 9.32552 ✓ (rounded down) | 9.3261759468 (from the printed bounds: 9.32616) | 9.32616 ✓ |
| constant P/4 − 1 | 9.3922583134 | 9.39226 ✓ (rounded up) | 9.4120436609 | 9.4120445 ✓ |
| λ* where the bound reaches 9λ | 28.85305 (exact); 28.853097 (printed constants) | 28.854 ✓ | 28.85573 (exact); 28.857139 (printed) | – |

The integer certificate for the second placement (coordinates ×10⁶, `isqrt` rounded down for lengths, +1 per
upper estimate) reproduces exactly T ≥ 178486708, M ≤ 159834388 in both orientations, and P ≤ 41648178
(P/4 ≤ 10.4120445).

**Threshold.** 0.32552 × 28.854 = 9.39255408 > 9.39226 ✓. log₂ 485,200,000 = 28.854004 and
500·log₂ 485,200,000 = 14427.0022, so 485200000^500 ≥ 2^14427 holds. I checked it exactly with Python big
integers. With the printed constants the true crossover is N ≈ 484,894,815; with the exact slope it is about
484,880,974. So 485,200,000 is a valid, slightly conservative threshold. 2^29 ≥ 485.2·10⁶ > 2^28, which confirms
"every binary block length of at least 29 bits". Note: the second ("steeper slope") placement alone needs
λ ≥ 28.857, which is above log₂ 485.2·10⁶. The advertised threshold therefore rests on the first placement. This
matches the Lean files: `Theorem.nine` goes through `Polygon`, while `Grid33TwoCuts.threshold` for the second
placement assumes λ ≥ 28.86. **All printed digits agree.**

## 4. Asymptotics

**Lower bound (derived, conditional on Thm 1.1).** I checked the construction line by line. Hubs (±1,0), (0,±1);
a = (t+1)/2, c = (a−1)/t. Doubly crossing ends go to (ia, ja), row-only ends to (ia, c), column-only ends to (c, ja).
Results:

- T = 16a + 16√2a = 4Aa with A = 4+4√2.
- (a−1)² + a² = (t²+1)/2.
- √((a−1)²+c²) = c√(t²+1), and √(a²+(1−c)²) = (a/t)√(t²+1), since 1−c = a/t.
- Hence M = (8√2 + 8)√(t²+1) = 2A√(t²+1).
- W = 4a ≥ 2.
- (1) becomes X(t+1−√(t²+1)) − t, maximised at t² = (X−1)²/(2X−1).
- At that t, √(t²+1) = X/√(2X−1), and the value is X − √(2X−1).
- The condition t ≥ 1 needs X ≥ 2+√2, and X = Aλ ≥ 9.657 for N ≥ 2. ✓

So log₂ P₂ ≥ Aλ − √(2Aλ−1), with exponent 4+4√2 ≈ 9.65685. This bound beats 9λ only from λ ≈ 45, which is why the
finite placements are used for the threshold. Their slopes 9.3255 and 9.3262 lie below 9.657, as they must, but
their constants are much smaller at λ ≈ 29. Consistent.

**Upper bound (derived, conditional only on Thm 4.1, which is an explicit integer construction independent of
Thm 1.2).** Bundle the four −−/++ wires as X (X₊ = −− end, X₋ = ++ end) and the four −+/+− wires as Y (Y₊ = −+,
Y₋ = +−). Then the row cut is X₊Y₊ | X₋Y₋ and the column cut is X₊Y₋ | X₋Y₊. These are exactly the two cuts of
Theorem 4.1 (p. 17): "On the cuts X₊Y₊ | X₋Y₋ and X₊Y₋ | X₋Y₊ respectively, T₊ and T₋ have flattening ranks at most
2^{n√(S+δ)+o(n)} and 2^{n√(S−δ)+o(n)}", with t = u = 1, S = 2, δ = 0, "over Z, so the same choices work over every
field". Projecting d_X, d_Y ≥ N⁴ down to N⁴ is a local restriction. The row-only wires multiply r(T₊) by N⁴ and leave
s(T₋) alone, and the column-only wires do the converse. So P₂ ≤ 2·N^{4+(4+η)√2+o(1)}. Correct. **Both directions
are derived, not asserted**, so lim log P₂ / log N = 4+4√2 holds conditionally on Thm 1.1 (lower) and Thm 4.1 (upper).

The upper bound is worth keeping in its own right. It shows the two-cut relaxation is at most N^{9.657}, so the
relaxation cannot by itself refute Conjecture 8.1. The note is right that it says nothing about networks: the
two-row side factor is a joint tensor on rows a, b.

**Side remark, "Why (1) alone leaves a finite gap".** I checked the scalar part. 6 − c − 2(a+b) equals
14/5 + (11/20)a² − 2a + (21/20)b² − 2b under a²+b² = 4, and this is ≥ 14/5 − 20/11 − 20/21 ≈ 0.029 > 0. I also
checked the per-wire saving bounds (‖dw−2u‖ ≥ d − 2⟨w,u⟩ + 2(1−⟨w,u⟩²)/(d+2), the eigenvalue 1+c, and monotonicity
in W ≥ 2). They look right to me, but this section is informal and not load-bearing.

## 5. Honest status

What the PR establishes, and on what it depends:

- **(a) Lean-checked in this PR, conditionally.** The local Lean files prove the following with the Euclidean price
  rules as an explicit hypothesis (the structure `EP`: wire prices, transport, value at most 1 for products at two
  hubs, and the F^{1/b} addition rule under `Shadow`):
  - the grouping lemma;
  - the bundle counts;
  - the integer certificates;
  - the asymptotic square bound;
  - the threshold arithmetic;
  - `Grid33.TwoCuts.rankSum_nine`: Σ_t min(rk Srow, rk Scol) ≥ |α|⁹ for |α| ≥ 485,200,000, on our own `Grid33.G`,
    `Srow` and `Scol`.

  The build is reviewed separately. The Lean docstring "Conjecture 4.15 for alphabets with at least 28.854 bits"
  on `nineBits` omits the `EP` hypothesis.
- **(b) On paper only.**
  - The correspondence between `EP` and Theorem 1.1. The note derives `add` from Thm 1.1(2), and I find that
    derivation correct.
  - The two-cut upper bound N^{4+4√2+o(1)} via Thm 4.1.
  - The geometric part of the N = 2 obstruction.
- **(c) Resting on the unrefereed manuscript.** Every bound above N⁸ rests on Theorem 1.1 of the unrefereed,
  AI-generated OpenAI manuscript. Its "over every field" content is Theorem 1.2, proved by a long contradiction
  argument (Sections 7–16), which this review did not and could not check. The upper bound rests on its Theorem 4.1,
  an explicit integral construction attributed there to [16, 22], not checked here beyond its statement. The
  manuscript's own Lean (`openai/math`, `EveryField.lean`, `matrix_spectral_plane`) has **not** been built or read
  by anyone here.
- **(d) External Lean check not reviewed.** The "full check", which replaces the `EP` hypothesis by OpenAI's Lean
  and is claimed to use only `[propext, Classical.choice, Quot.sound]`, lives in the external repository
  `joshsymonds/counting-room` at commit 6f5bc82…, pinned to `openai/math` at commit d8a83e9…. It is not reviewed
  here. If it builds as claimed, it would amount to a machine-checked construction of a Euclidean spectral plane over
  every field. That is an extraordinary result and should be independently replayed, including checking that the
  imported statement means what Theorem 1.1(2) says, before anyone relies on it.
- **(e) Open.** The range 2 ≤ N < 485,200,000 of Conjecture 8.1, where only S ≥ N⁸ from §8.4 is proved. The true
  network exponent: the PR shows only lower bound > 9 conditionally, and two-cut value 4+4√2. Any unconditional
  improvement over N⁸.

## 6. Factual errors and overstatements

- **No mathematical or numerical errors found** in the note's prose, tables or derivations.
- **Title overstates.** "Prove the 3×3 grid bound for N ≥ 485,200,000 over every field (Conjecture 8.1)" claims a
  proof. The argument is a proof *conditional on* Theorem 1.1 of an unrefereed manuscript, or on unreviewed external
  Lean. "Conditional proof" or "assuming Euclidean spectral prices" should be in the title.
- **Note, header (lines 7–8):** "The lower bounds hold over every field, with no restriction on the number of
  summands" is stated without the dependence on Theorem 1.1. Only line 3 ("takes Euclidean prices as a parameter")
  hints at it. Suggest "Assuming Theorem 1.1 of [OpenAI], the lower bounds hold …".
- **Our §8.7 addition** ("gives a partial result on Conjecture 8.1 … The full Lean check derives the price rules")
  should add "conditional on Theorem 1.1 of [OpenAI, unrefereed]; the external Lean check has not been replayed
  here", and should correct §8.8's status row accordingly rather than marking anything as proved.
- **Version citation.** The PR and `Prices.lean` cite the 24 November preprint, but the URL now serves the
  10 December community revision. The theorem numbers and pages match in the revision. The citation should pin the
  version, for example by a hash.
- **PR description:** "the grid cost satisfies S ≥ N⁹" in bold, without the condition. It is otherwise candid that
  the small-N range and the network exponent remain open.
- I could not verify the cited "Conjecture 4.15 in the paper (hexagonmath.org/pdf/2611.00149v1)", and I did not try
  to.
