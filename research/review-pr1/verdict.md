# PR #1 (joshsymonds, "Prove the 3×3 grid bound for N ≥ 485,200,000 over every field") — verdict

Reviewed 16 Dec 2026 at head `3688dcb` (4 commits, +1212/−0, 9 files, on top of `main`, no base file changed).
Two independent AI referee passes (`lean-audit.md`: build, axioms, statement audit; `math-review.md`: the
argument, the external theorem it uses, numerics, asymptotics), then a lead check of the main statement and
the `EP` hypothesis in the PR's Lean. Nothing has been posted to the PR.

## What the PR establishes

**Lean (in this PR, compiles, axioms `propext, Classical.choice, Quot.sound`, no sorry/native_decide):**
`Grid33.TwoCuts.rankSum_nine`: for every field K and finite alphabet A with |A| ≥ 485,200,000, **if** the six
"Euclidean price" rules `EP Wire A K` hold (a price function on placed arrays: zero on 0, exact price of a
matching, cost of moving legs, purity at distance 2, and b⁻¹-power subadditivity under a width bound), **then**
every finite family with Σ T_i = Grid33.G has Σ_i min(rank flat Srow T_i, rank flat Scol T_i) ≥ |A|⁹. This is
our `Grid33.rankSum_ge` (§8.4) with 8 → 9, plus the `EP` hypothesis and the threshold. All constants
(485,200,000; 9.32552λ − 9.39226; the wire/travel/tour bounds) are proved inside Lean, none assumed.

**On paper, checked here and found correct:** (i) P₂(N) ≤ S, the passage from Conjecture 8.1's network cost
Σ 2^{c_t} to the sum of cheaper cut ranks — the author's own question; it matches §8.1 exactly
(cost = log₂ d_ab d_ac d_bc, so r ≤ d_ac d_bc ≤ 2^c) and is the same step §8.4 already takes; (ii) the
two-wire reduction is lossless; (iii) every step of the Euclidean-price argument is either elementary or a
correct application of Theorem 1.1 / Cor. 6.2 / eq. (2.3) of OpenAI's "Euclidean geometry in the asymptotic
spectrum of tensors" (24 Nov 2026); (iv) the numerics (T, M, P/4, both placements, the integer certificate,
the threshold) agree to all printed digits, rounded in the safe direction; (v) the two-cut optimum
N^{4+4√2+o(1)} is derived in both directions, so the two-cut relaxation can never refute Conjecture 8.1.

**Not established here:** that `EP` holds for any alphabet with N ≥ 2. Its only in-repo model is |A| = 1.
Its truth over every field is exactly the content of the OpenAI manuscript's Theorem 1.1, which is unrefereed,
AI-generated, and whose own Lean (`openai/math` `EveryField.lean`) nobody here has built. The PR's "full Lean
check" (`Grid33.TwoCuts.Checked.nine`) lives in the author's external repository `joshsymonds/counting-room`,
imports OpenAI's development, and was not reviewed. The range 2 ≤ N < 485,200,000 and the true network
exponent remain open; the matching upper bound and the geometric part of the N = 2 obstruction are on paper.

## Honest one-line status

Conjecture 8.1 holds for N ≥ 485,200,000 over every field **conditional on OpenAI's Theorem 1.1** (Euclidean
spectral plane over every field); the reduction from that theorem to the conjecture is machine-checked
(with the theorem's consequences as hypotheses) and correct. Unconditionally, S ≥ N⁸ (§8.4) is still the
best proved.

## Consequence for our own text

If Theorem 1.1 holds, the proof uses only the Srow and Scol ranks of each term, contradicting §8.7's "a proof
has to use that a row-network's three cuts are produced by one triple of bonds", and it sits outside the
§8.2–8.3 barrier (which concerns subadditive functionals of flattenings; the Euclidean price combines two
ranks non-linearly through r^p + s^p). §8.3 and §8.7 need qualifying whatever happens to the PR.

## Recommendation: accept after small wording changes (request changes, then merge)

1. Title and note header: "Prove … over every field" → state the condition ("conditional on the Euclidean
   spectral plane of [OpenAI, Thm 1.1]"), and the bold S ≥ N⁹ in the description likewise.
2. The 5-line addition to `research/engine2-decorrelated.md` §8.7 should say "conditional on …", and we should
   qualify §8.3/§8.7 ourselves (our edit, not the author's).
3. Pin the citation: the URL now serves a 10 Dec community revision, not the 24 Nov version cited (theorem and
   page numbers still match; sha256 of the current PDF begins c47ed2b5).
4. Docstring of `nineBits` omits the `EP` hypothesis; `threshold`'s `price` hypothesis is never discharged and
   the second-placement constants are unused by the main theorems — say so or drop them.
5. Note for us, not the author: `lean/EthFollowup/Barriers/DecorrelatedGrid32.lean` (`M_H`, line 74) fails
   under Lean/Mathlib v4.36 (unqualified `submatrix_apply`/`one_apply`); drift in our base, not the PR. The
   root `lean/` project pins v4.34.1 and was not rebuilt here.
6. The new modules are not imported from `lean/EthFollowup.lean`, so `lake build` will not touch them;
   either add them to the root or document that `research/Grid33TwoCuts.lean` is built by hand.
