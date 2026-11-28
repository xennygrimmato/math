# mcq: does degree > 2 help for sets of quadratic forms over F₂?

Tools for the question studied in `research/mm/quadratic-question.md`:

> For a set of quadratic Boolean functions, is the multiplicative complexity MC (XOR-AND
> circuits, AND inputs arbitrary) equal to the quadratic complexity MC_q (every AND gate
> multiplies two affine functions of the inputs)?

Known for one and two forms (Mirwald–Schnorr 1992); open for three or more (Boyar–Find 2018).
Everything here works with a *space* T of quadratic forms modulo affine functions, i.e. a
subspace of the alternating bilinear forms on F₂ⁿ, because MC and MC_q depend only on that
space and are invariant under GL_n(F₂) (and under translations, which act trivially).

The results, tables and proofs are in the research note. This file documents the programs,
the encodings and how to re-run.

## Files

| file | what it does |
|---|---|
| `src/forms.rs` | forms as bit masks; rank table; restriction to a hyperplane; `Solver::mcq` (exact MC_q); `Solver::lb` (restriction lower bound) |
| `src/orbits.rs` | all m-subspaces of F₂^N as reduced echelon bases; orbits under GL_n by flood fill |
| `src/stab.rs` | n = 6: covering sets of 3- and 4-spaces through orbit representatives of 2-spaces and stabiliser elements |
| `src/search.rs` | exact circuit search; a port of `tools/mc222/src/main.rs` to 64-bit truth tables, plus the greedy rule (Lemma G below) |
| `src/main.rs` | command line: `orbits`, `scan`, `scanfile`, `reps6`, `mcq`, `search`, `lemmaq` |
| `lemma_q.py` | second implementation of the check of Lemma Q (Python + numba) |
| `check_mcq.py` | second implementation of MC_q and of the restriction lower bound; re-computes the columns of the scan tables |
| `orbits_check.py` | second implementation of the orbit count (for N·m ≤ 30 bits) |
| `gen_cnf_forms.py` | CNF "there is a circuit with k AND gates"; imports the encoder of `tools/mc222/gen_cnf.py` unchanged and only supplies the targets |
| `run_sat_forms.py` | for each row of a scan table: CNFs for k = MC_q − 1, CaDiCaL with LRAT proof, `lrat-check` |
| `verify_generic.py` | evaluates a circuit file on all inputs against the target polynomials written in the file |
| `families.py` | structured families (field and polynomial multiplication, power maps, matrix maps) |
| `nice.py` | finds a sparse member of an orbit, for display |
| `results/` | the tables (TSV), SAT records with sha256 of every CNF and proof, logs |

Nothing in `tools/mc222` is modified. Two things are reused from it: the search algorithm
(ported, see the header of `src/search.rs`) and the CNF encoder (imported).

## Encoding

* Pairs (i, j), i < j, of variable indices 0..n−1 are listed in lexicographic order; N = n(n−1)/2.
* A form is an N-bit mask: bit p is the coefficient of x_i x_j for the p-th pair. Written in hex.
* A space is a comma-separated list of forms, e.g. `210,88,4a` for n = 5 is
  {x1x2+x3x4, x0x4+x2x3, x0x2+x0x4+x1x4}. The canonical basis is the reduced echelon basis
  with pivots at the highest set bits, in decreasing order.
* Circuit files are those of `tools/mc222` (lines `G u-list | v-list` and `O name list`; index
  0 is the constant 1, 1..n the inputs, n+1+i gate i) with added lines `T name polynomial`
  that define the targets. `verify_generic.py` reads the targets from the file.

## What is computed, and why it is correct

Model, normal form N1, the rem lemma N2 and Lemma H are those of `tools/mc222/README.md`;
they hold for every target set. A = affine functions, S = current span, T = targets,
m = dim T modulo A, rem(S) = dim(S+T) − dim S.

**MC_q (`Solver::mcq`).** MC_q(T) is the least dimension of a space W ⊇ T that is spanned by
its elements of rank 2 (if T ⊆ span of k rank-2 forms, their span is such a W of dimension
≤ k; conversely a basis of W consisting of rank-2 forms is a quadratic circuit). Such a W of
dimension m + h can be written T + ⟨r_1, …, r_h⟩ with r_i of rank 2. For h = 0, 1, 2, … the
program tries every set of h rank-2 forms (in increasing order) and tests whether the rank-2
elements of T + ⟨r_1..r_h⟩ span it. The first h that works gives MC_q = m + h. The second
implementation (`check_mcq.py`) enumerates all h-dimensional subspaces of a complement of T
instead, and decides rank ≤ 2 by the Plücker relations.

**Restriction lower bound (`Solver::lb`).** Let T|L be the space of restrictions of the forms
to the hyperplane ker L.

> **Lemma R.** MC(T) ≥ 1 + min over 2-dimensional spaces P of linear forms of
> max over nonzero L ∈ P of MC(T|L). Also MC(T) ≥ m.

*Proof.* The first gate of a circuit with k gates is a·b with a, b affine; let P be the span of
their linear parts. For L the linear part of a (of b; of a+b), restrict all functions to the
hyperplane a = 0 (b = 0; a = b): the first gate becomes 0 (0; the affine function a), so the
remaining k − 1 gates compute T on that hyperplane. A translate of ker L gives the same forms
modulo affine functions. The second bound is the dimension count: each gate adds at most one
dimension to S. ∎

If MC = MC_q is known for all spaces in n − 1 variables, MC(T|L) may be replaced by
MC_q(T|L); the result is the column `LB`. The same data give the *viable* first gates for a
circuit with k gates: planes P with MC_q(T|L) ≤ k − 1 for all three L. `scan` searches only
those (`--allroots` searches all planes and uses no induction hypothesis).

**Circuit search (`src/search.rs`).** As in `tools/mc222` (states are spaces S of truth
tables, memoised exactly). One addition, used only with `--greedy`:

> **Lemma G (greedy reducers).** Let g = u·v with u, v ∈ S and g ∈ (S+T) \ S. Then T can be
> reached from S with b more gates if and only if it can be reached from S + ⟨g⟩ with b − 1.

*Proof.* "If" is clear. For "only if", let g_1..g_b be gates from S with T ⊆ S_b. The same
gates are valid from S' = S + ⟨g⟩, and they reach S_b + ⟨g⟩ = S_b (because g ∈ S + T ⊆ S_b).
Since dim S_b ≤ dim S + b = dim S' + b − 1, at least one of the gates does not raise the
dimension from S' and can be dropped (N1). ∎

So when a reducer is available the search takes one and does not branch. All tables for
n ≤ 5 and the n = 6 rows not marked `greedy` were produced without this rule; the n ≤ 5 scans
were repeated with it and give the same verdicts.

**Orbits.** `orbits n m` visits every m-subspace of F₂^N once (reduced echelon matrices), floods
its orbit under two generators of GL_n(F₂) (a transvection and the cyclic shift), and asserts
that the orbit sizes add up to the Gaussian binomial. For 2m > N it uses duality: U ↦ U^⊥
(dot product of coefficient vectors) maps orbits of m-spaces bijectively to orbits of
(N−m)-spaces, because the matrix of the action of M^{-T} is the inverse transpose of the
matrix of the action of M. `--direct` avoids duality; for n = 5, m = 6 both ways give 57 orbits
with the same sizes and the same MC_q histogram.

**n = 6 (`src/stab.rs`).** The 3- and 4-spaces are too many to enumerate, so a covering set is
built: the 14 orbits of 2-spaces are computed exhaustively (178 940 587 subspaces, breadth
first, with the generator that reached each one). Every space T of dimension d ≥ 3 can be
moved so that it contains the representative U_i, where i is the least orbit index among the
2-subspaces of T. Stabiliser elements of U_i are obtained as w·P_k⁻¹ (w a random word,
k = U_i∘w, P_k the transporter read off the breadth-first tree; each is checked to fix U_i).
They act on Λ²/U_i; one space U_i + H is output per orbit of (d−2)-subspaces H, if all its
2-subspaces have index ≥ i. Soundness needs only that the elements used fix U_i; if they
generated a proper subgroup the list would be longer, not incomplete. The lists have 169
spaces for d = 3 and 11 089 for d = 4 (upper bounds for the numbers of orbits).

**Lemma Q (`lemmaq`, `lemma_q.py`).** See the research note, section 3. The programs check it
for all pairs of functions of degree ≤ 2 in at most 6 variables (u up to affine equivalence
for n = 6), which the note shows to be enough.

## Re-running

```
cargo build --release
B=target/release/mcq
$B lemmaq 6 ; python3 lemma_q.py 3 4 5 6           # Lemma Q, two implementations
for n in 3 4 5; do for m in $(seq 1 $((n*(n-1)/2))); do $B scan $n $m > out/scan_n${n}_m$m.tsv; done; done
python3 check_mcq.py out/scan_n*_m*.tsv             # MC_q and LB recomputed independently
python3 orbits_check.py 5 3 <($B orbits 5 3)        # orbit sizes recomputed independently
python3 run_sat_forms.py <cadical> <lrat-check> out/sat_n5.tsv out/scan_n5_m*.tsv
$B reps6 3 > out/reps_n6_m3.txt ; $B scanfile 6 out/reps_n6_m3.txt --journal out/j3 > out/scan_n6_m3_reps.tsv
$B reps6 4 > out/reps_n6_m4.txt ; $B scanfile 6 out/reps_n6_m4.txt --journal out/j4 --limit 300000 > ...
$B mcq 5 210,88,4a                                  # one space: MC_q, witness, restriction data
$B search 6 5 "x0x3;x0x4+x1x3;x0x5+x1x4+x2x3;x1x5+x2x4;x2x5"   # any targets, as ANF
python3 families.py
```

CaDiCaL 2.1.3 and `lrat-check` (drat-trim) are built by the first lines of
`tools/mc222/run_all.sh`. `reps6` needs about 1.2 GB of memory; everything else is small.
`scan`/`scanfile` columns: n, m, index, space, orbit size (0 if unknown), MC_q, LB, number of
first gates searched, result, states, seconds. Results: `LB` (bound tight, no search), `SEARCH`
(no circuit with MC_q − 1 gates), `ABORTED` (state limit hit), `COUNTEREXAMPLE` (a circuit
with MC_q − 1 gates was found; none occurs).
