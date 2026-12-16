# PR #1 (xennygrimmato/math, author joshsymonds): Lean audit

Scope: the Lean files of the PR head tree, compiled with the local Lean v4.36.0 + Mathlib v4.36.0 build in
`research/ports/lean`, not with the repo's own v4.34.1 toolchain. No PR script was run. The PR text was treated as untrusted.

## 1. Build results

The PR does not modify any base file. `DecorrelatedRank.lean`, `DecorrelatedGrid32.lean` and `DecorrelatedGrid33.lean`
in the PR tree are byte-identical to our `main`.

| file | result under v4.36.0 | warnings | time |
|---|---|---|---|
| DecorrelatedRank (base) | OK | none | 306 s (cold olean cache) |
| DecorrelatedGrid32 (base) | **FAIL as shipped** (version drift, base file, not the PR's fault); OK after a one-line scratch patch | 5 linter warnings (unused names / simp args) | 2 s |
| DecorrelatedGrid33 (base) | OK | 3 linter warnings (unused simp arg, unused variable `hd`) | 2 s |
| Grid33Prices/Prices (PR) | OK | none | 3 s |
| Grid33Prices/Model (PR) | OK | none | 2 s |
| Grid33Prices/Plane (PR) | OK | none | 6 s |
| Grid33Prices/Polygon (PR) | OK | none | 19 s |
| Grid33Prices/Theorem (PR) | OK | none | 3 s |
| research/Grid33TwoCuts.lean (PR) | OK | none | 2 s |

The Grid32 drift is in `theorem M_H` (line 72–75). Under v4.36 the line
`simp only [M, H, eY, Equiv.coe_fn_mk, Equiv.refl_apply, submatrix_apply, one_apply]` leaves the goal
`1 = 1 ((Equiv.refl (Q4 α)) …) (…)` unsolved: the bare `submatrix_apply`/`one_apply` no longer fire. The only change
in the scratch copy was replacing it with
`simp only [M, H, eY, Equiv.coe_fn_mk, Equiv.refl_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.coe_refl, id]`.
After that the file compiled, and `Grid32.rankSum_ge` still depends only on [propext, Classical.choice, Quot.sound].
No PR file needed any change. The Grid33Prices chain imports only Mathlib, so it does not depend on this patch.
Grid33TwoCuts imports DecorrelatedGrid33 and therefore Grid32 transitively.

### Axioms

A scratch file importing `Grid33TwoCuts` printed `#print axioms` for every public theorem:

* Prices: boxShadow, tourShadow, EP.segment, segSum, combine, priceBound
* Model: rectangles, freeze_matching, net_bound, group_bound
* Plane: lengths, transport, travel_eq, binary_gap
* Polygon: Polygon.tour, Polygon.wires, Polygon.spokes, polygon
* Theorem: parametric, optimize, grid, exponent, nineBits, nine
* Grid33TwoCuts: group, bundles, certificate, threshold, wire_bijective, cut_eq, relabel_G, realize, toNetworks, rankSum_grid, rankSum_nine
* base: Grid33.rankSum_ge

**Every one** reports `[propext, Classical.choice, Quot.sound]`. The private helpers are covered transitively.

* No `sorry`, `native_decide`, `axiom`, `implemented_by`, `extern` or `unsafe` appears in the PR Lean files (checked with grep).
* The large computations (`2^14427 ≤ 485200000^500`, `certificate`, `bundles`, `wire_bijective`, `cut_eq`) use
  `decide +kernel`. That is kernel reduction and adds no `Lean.ofReduceBool`.
* **`Grid33.TwoCuts.Checked.nine` is NOT in this PR or in the repo.** It, and `Checked.square/linear/exponent`, exist
  only in the external repo `joshsymonds/counting-room` (`research/tulsyan/bridge/RankBounds.lean` @6f5bc82). That file
  instantiates the price hypothesis from OpenAI's `EveryField.lean`. I neither fetched nor checked it.

## 2. Statement audit

### Main statements (as printed by `#check`)

```
Grid33.TwoCuts.rankSum_nine : ∀ {A K : Type} [Fintype A] [DecidableEq A] [Field K] [Nonempty A]
  (P : CountingRoom.Tulsyan.EP CountingRoom.Tulsyan.Wire A K),
  485200000 ≤ Fintype.card A →
  ∀ {ι : Type u_1} (s : Finset ι) (T : ι → Lossy.Tensor K Grid33.L A),
    ∑ i ∈ s, T i = Grid33.G →
    Fintype.card A ^ 9 ≤ ∑ i ∈ s, min (flat Grid33.Srow (T i)).rank (flat Grid33.Scol (T i)).rank

Grid33.TwoCuts.rankSum_grid : (same hypotheses, without `large`) →
  coeff * bits A - √(2 * (coeff * bits A) - 1) ≤ logb 2 (∑ i ∈ s, min (…Srow…).rank (…Scol…).rank)
  -- coeff = 4 + 4√2, bits A = log₂ |A|

CountingRoom.Tulsyan.nine : ∀ {A K I J : Type} … (P : EP Wire A K) (R : I → Net true A K) (C : J → Net false A K),
  groupT R + groupT C = matching Full A K → 485200000 ≤ card A → card A ^ 9 ≤ total R + total C
```

`G`, `Srow`, `Scol`, `flat`, `L` are the base repo's own definitions. Grid33TwoCuts imports `DecorrelatedGrid33`
and uses them directly, and the relabelling into the PR's model (`wire_bijective`, `cut_eq`, `relabel_G`) is
kernel-checked. The conclusion of `rankSum_nine` is therefore literally the conclusion of `Grid33.rankSum_ge`
with exponent 8 replaced by 9.

### The hypothesis: the "Euclidean price" structure `EP` (verbatim, Prices.lean)

```lean
structure EP (E A K : Type) [Fintype E] [Fintype A] [DecidableEq A] [Field K] where
  F : (Legs E → Pt) → ArrayT E A K → ℝ
  nn : ∀ p T, 0 ≤ F p T
  zero : ∀ p, F p 0 = 0
  wires : ∀ p, F p (matching E A K) =
    (2:ℝ) ^ ((∑ e, d (p (e,false)) (p (e,true))) * bits A / 2)
  move : ∀ p q T, F q T ≤ F p T *
    (2:ℝ) ^ ((∑ i, d (p i) (q i)) * bits A / 2)
  pure : ∀ p u v f g, d u v = 2 → LocalAt p u f → LocalAt p v g → F p (f*g) ≤ 1
  add : ∀ p (b : ℝ), 0 < b → Shadow p b →
    ∀ T U, F p (T + U) ^ b⁻¹ ≤ F p T ^ b⁻¹ + F p U ^ b⁻¹
```

Definitions used by the structure:

* `Legs E = E × Bool` (two ends per wire); `ArrayT E A K = (Legs E → A) → K`.
* `d` is the Euclidean distance on ℝ².
* `matching` is the product over wires of `[x(e,0) = x(e,1)]`.
* `LocalAt p u f` means f depends only on the legs placed at the point u.
* `Shadow p b` means there are segments (u_k, v_k) with Σ|u_k − v_k| ≤ 4b such that, for every g ∈ ℝ² and all legs
  i, j, 2(⟨g,p_i⟩ − ⟨g,p_j⟩) ≤ Σ_k |⟨g,u_k − v_k⟩|.

In plain mathematics, for the fixed wire set E = Wire (16 wires) with N = |A| and λ = log₂ N, the hypothesis is a
function F(p, T) ≥ 0 of a placement p of the 32 leg ends in the plane and an array T. It must satisfy:

1. F(p, 0) = 0.
2. F(p, matching) = N^{(total wire length under p)/2}, with equality.
3. Moving the legs from p to q multiplies F by at most N^{(Σ displacements)/2}.
4. A product f·g, with f depending only on the legs at u, g only on the legs at v, and |u − v| = 2, has F ≤ 1.
5. F^{1/b} is subadditive under ordinary addition of arrays whenever Shadow(p, b) holds, i.e. roughly whenever b
   bounds half the mean width of the configuration.

Every theorem takes a single P for the given (A, K). There is no quantifier over fields beyond that: for each A, K
the conclusion holds if an EP for (Wire, A, K) exists.

### a. Are the hypotheses consistent?

* **Satisfiable for |A| = 1.** F p T := (if T = 0 then 0 else 1) satisfies all six fields: bits = 0, so `wires` and
  `move` read F = 1 and F q ≤ F p; `pure` holds trivially; `add` holds because T + U ≠ 0 forces T ≠ 0 or U ≠ 0. This
  model is useless for the theorem, which needs |A| ≥ 485,200,000.
* **For |A| ≥ 2 I could not establish satisfiability from in-repo material, and I found no contradiction.**
  * The only lower bounds on F come from `wires`, transported by `move`. All upper bounds come from `pure`, `add`,
    `zero` and `move`.
  * I checked the obvious collision points: single wires at distance 0, at distance 2 and at distance D, wires split
    into two halves, and two rotated hub pairs on one wire. Each time the derived bounds reduce to the triangle
    inequality or to true rank facts.
  * `wires` gives a matrix identity at distance D the price N^{D/2}, not N. This is **not** inconsistent with the other
    fields, because `pure` only applies to factors at exactly distance 2 and F is never asserted to be invariant
    under re-placement.
  * It matches the note's normalisation F = 2^{H/2} with 2^{H/W} the additive, normalised quantity. A wire of length D
    has W = D and H = Dλ, so 2^{H/W} = N. The `add` field is exactly "(2^{H/W})^{W/(2b)} is subadditive when
    W ≤ 2b", which follows from subadditivity of 2^{H/W} plus concavity of x^θ for θ ≤ 1.
  * None of the fields is a numerical or sign contradiction (no field requires both additivity and strict
    subadditivity, and no field imposes incompatible bounds).
* **Necessary condition and what is known.**
  * Through the in-repo proofs, EP for (A, K) implies P₂(N) ≥ N^{4+4√2−o(1)} ≈ N^{9.657}.
  * Here P₂(N) is the minimum over G = R + C of rank_{Srow}(R) + rank_{Scol}(C).
  * So EP for (A, K) is unsatisfiable if some field K has a decomposition beating N^{9.657−o(1)}.
  * The only known upper bounds are the trivial N^{12} and the PR's paper claim N^{4+4√2+o(1)}, which matches. Neither
    contradicts EP.
  * Whether EP holds for large N over every field is exactly what the external instantiation (OpenAI's Theorem 1.1 /
    `matrix_spectral_plane`) claims. That is outside this repo and unverified here. If that instantiation failed for
    some field (e.g. small characteristic), the in-repo theorem would be vacuous for that field, though not false.
* **Conclusion on (a).** The hypotheses are not visibly contradictory. Non-vacuity for |A| ≥ 485.2M is not
  established in-repo.

### b. Does the conclusion say what is claimed? Comparison with `Grid33.rankSum_ge` and Conjecture 8.1

* `rankSum_nine` has the same objective, cuts, target and arbitrary finite family as `Grid33.rankSum_ge`
  (∑ min(rank flat Srow, rank flat Scol) ≥ |α|^8). The exponent becomes 9. The additions are:
  1. the hypothesis `P : EP Wire A K`, an unproved interface in this repo;
  2. `485200000 ≤ Fintype.card A`;
  3. A and K are in `Type` rather than `Type*`. This is a minor universe restriction.
* So the rank-sum form of the requested statement holds **only conditionally on EP**: for every field K and every
  finite α with |α| ≥ 485,200,000, given an EP for (Wire, α, K), every finite family summing to Grid33.G has
  Σ_t min(rank flat Srow T_t, rank flat Scol T_t) ≥ |α|^9.
* Gaps between this and Conjecture 8.1 (engine2-decorrelated.md §8.7):
  1. **Conditional on EP.** That is the entire geometric and spectral content.
  2. **Range of N.** The conjecture is for every N. Lean covers N ≥ 485,200,000 (and N = 1 trivially); 2 ≤ N < 485.2M
     is open, as the PR itself says. `rankSum_grid` gives a bound at every N, but it is below 9λ until λ is large.
  3. **Objective.**
     * The conjecture bounds Σ_t 2^{c_t} over row and column networks. Lean bounds Σ_t min(r, s) over arbitrary terms.
     * The step "a row network has r(T_t) ≤ d_ac·d_bc ≤ 2^{c_t}" (and the same for columns) is on paper only. It is
       easy, given that cost is the log of the product of bond dimensions as in §8.6.
     * The rank form is a relaxation that is stronger than the conjecture within its range, because any decomposition
       is allowed.
  4. **The network model is not linked to G in Lean.** `Tulsyan.nine` (Theorem.lean) is stated for the PR's own
     relaxed `Net` model against `matching Full A K`, not for Grid33.G. The only Lean link to Grid33.G goes through
     ranks in Grid33TwoCuts.
  5. **Upper bound not in Lean.** The upper bound N^{4+4√2+o(1)} on P₂, and the "geometric part" of the N = 2
     obstruction, are paper-only. `binary_gap` is only the scalar inequality.
  6. The conjecture's "equivalently, the tailored hub profile is not realisable" reformulation is not addressed.

### c. Where the constants enter, and whether they are proved

* **485,200,000** is the hypothesis `large` of `Tulsyan.nine` and `rankSum_nine`.
  * `nine` proves `2^14427 ≤ 485200000^500` (`decide +kernel`), hence log₂ N ≥ 14427/500 = 28.854.
  * It then applies `nineBits`, whose hypothesis is `28.854 ≤ bits A`.
  * `nineBits` uses `polygon`'s 9.32552λ − 9.39226 ≥ 9λ, which holds iff λ ≥ 28.8531. Proved by linarith.
* **9.32552 and 9.39226** are the conclusion of `polygon`, proved from `priceBound` with:
  * `Polygon.wires`: w ≥ 178.2397167272;
  * `Polygon.spokes`: m ≤ 159.588675798 for both hub pairs, at z = 0.876;
  * `Polygon.tour`: `Shadow place 10.39226`, via `tourShadow` (tour length ≤ 4·10.39226).

  Then (w − m)/2 = 9.32552046 ≥ 9.32552 and b − 1 = 9.39226. All three bounds are proved with exact rational
  square-root bounds (`Real.sqrt_le_iff` / `Real.le_sqrt` + `norm_num`). **Proved, not assumed.**
* **10.39226** is the Shadow width parameter b (proved, as above).
* **4 + 4√2** (`coeff`) enters `grid` / `rankSum_grid` via `parametric` + `optimize`. Proved.
* **178.486708, 159.834388, 41.648178, 28.86** (the second placement) appear only in `Grid33TwoCuts.certificate`
  (integer arithmetic, `decide +kernel`, proved) and `threshold`. `threshold` is a pure real-arithmetic lemma whose
  `price` hypothesis is never discharged. **Neither is used by `rankSum_grid` or `rankSum_nine`**; they are decorative.
* The only assumption is EP. No numeric constant is assumed.

### d. Do the price rules match the PR note's description?

* The note ("Verification scope") says F = 2^{H/2} is nonnegative, vanishes at zero, prices the matching wires,
  bounds transport, gives product vectors at two hubs a value ≤ 1, and adds with a width bound 2b expressed via
  `Shadow`. That is exactly the six fields above, so the transcription matches the note's own description.
* Two of the fields are weaker than a generic statement, which is safe:
  * `pure` only requires d(u, v) = 2;
  * `add` is required only under `Shadow`.
* The strong ingredient is the **equality** in `wires` (price of the 16 matching wires = N^{T/2}, T = total length).
  It is the sole source of the lower bound.
* Also assumed and unverified:
  * that these rules follow from Theorem 1.1 / Corollary 6.2 of the OpenAI "Euclidean geometry in the asymptotic
    spectrum of tensors" manuscript over **every field**;
  * the external `Adapter.lean` / `Grid.lean` derivation.

## 3. research/check-grid33-sources.py (read only, not run)

It takes one CLI argument, the path to a local counting-room checkout. It reads the six PR Lean files and replaces
the import prefix `import EthFollowup.Barriers.Grid33Prices.` with `import ` on lines starting `import `. It then
compares the bytes with `<checkout>/research/tulsyan/<name>`, prints "Matched X" or exits with "Source mismatch".

* It does only file reads, byte comparison and printing.
* It makes no writes, no network access, no subprocess calls and no `eval`.
* It imports only `argparse` and `pathlib`.
* It cannot do anything beyond comparing files, except raise an exception if a file is missing.
* Its value is limited: it only shows that the local copies match the external repo. It does not check the external
  `bridge/` files that discharge EP.

## 4. Verdict

* **(i) Compiles?** Yes. All six PR Lean files compile under Lean/Mathlib v4.36.0 with no errors and no warnings.
  The only failure is a v4.36 version-drift break in the unchanged base file `DecorrelatedGrid32.lean` (`M_H`
  simp-only line), fixed in the scratch copy by qualifying `Matrix.submatrix_apply` / `Matrix.one_apply`. It was not
  tested under the repo's v4.34.1 toolchain.
* **(ii) Axioms clean?** Yes. Every theorem reports [propext, Classical.choice, Quot.sound]: no sorry, no
  native_decide, no custom axioms. `Checked.nine` is not in this repo; it exists only externally and is unchecked.
* **(iii) Hypotheses non-vacuous?** Not demonstrably.
  * EP is satisfiable for |A| = 1 (trivial model).
  * No contradiction is visible for large |A|.
  * Its satisfiability for |A| ≥ 485.2M over a given field is equivalent in strength to an unproved spectral-geometry
    claim, which the PR supplies only externally.
* **(iv) What the in-repo Lean establishes.** For every field K (in `Type`) and every finite alphabet A with
  |A| ≥ 485,200,000, *if* there is a function F satisfying the six Euclidean-price rules `EP Wire A K`, then every
  finite family T_t with Σ T_t = Grid33.G satisfies Σ_t min(rank flat Srow T_t, rank flat Scol T_t) ≥ |A|^9 (and
  ≥ 2^{(4+4√2)λ − √(2(4+4√2)λ − 1)} for every |A|). The EP rules themselves, the passage to network costs Σ 2^{c_t}
  (Conjecture 8.1), the range 2 ≤ N < 485.2M and the matching upper bound are all outside the in-repo Lean.
