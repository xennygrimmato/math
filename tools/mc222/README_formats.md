# mc222, further formats: ⟨2,2,3⟩, ⟨1,2,4⟩, ⟨1,3,3⟩ and three 2×2 formats with shared structure

This file extends `README.md` (model, lemmas N1–N3 and H, the two methods, §7 for ⟨1,2,3⟩) to
the next formats. The model, the lemmas and both methods are unchanged. Everything below is over
F₂ in the Boolean model: XOR and constants are free, AND gates may multiply any two affine
combinations of inputs and earlier gates, and x² = x.

## Results

MC is the multiplicative complexity. "k refuted" means that no circuit with ≤ k AND gates exists.

| format | inputs → outputs | bilinear rank over F₂ | proved | method (A) exact search | method (B) SAT + checked LRAT | MC |
|---|---|---|---|---|---|---|
| A ↦ A² (2×2), `sq22` | 4 → 3 (+1 dependent) | n/a (not bilinear) | k=2 refuted; 3 found | k=2 none (N2: rem = 3); k=3 found | k=2: plain CNF UNSAT, proof VERIFIED; k=3 SAT | **3** |
| AB+BA (2×2), `comm22` | 8 → 3 (+1 equal) | **5** | k=4 refuted; 5 found (bilinear) | k=4 none (45 orbits, 54 states); k=5 found | k=4: 45×4 = 180 cubes UNSAT, all VERIFIED; k=5 SAT | **5** |
| AB, A, B symmetric 2×2, `sym22` | 6 → 4 | **6** | k=5 refuted; 6 found | k=5 none (82 orbits, 129 states); k=6 found | k=5: 82×5 = 410 cubes UNSAT, all VERIFIED; k=6 SAT | **6** |
| ⟨1,2,4⟩, `mm124` | 10 → 4 | 8 | k=6 refuted; 8 found | k=5 none (13 orbits; also all 174 251 planes); k=6 **not finished** | k=5: 65 cubes; **k=6: 13×15 = 195 cubes UNSAT, all VERIFIED**; k=7 **not run** (infeasible here) | **7 or 8** |
| ⟨1,3,3⟩, `mm133` | 12 → 3 | 9 | k=5 refuted (also follows from MC⟨1,2,3⟩ = 6) | k=4 none (24 orbits) | k=4: 96 cubes; k=5: 24×10 = 240 cubes UNSAT, all VERIFIED | **6 to 9** |
| ⟨2,2,3⟩, `mm223` | 10 → 6 | 11 (Hopcroft–Kerr) | k=7 refuted; 11 found | k=7 none (159 orbits; also all 174 251 planes) | k=7: 159×7 = 1113 cubes UNSAT, all VERIFIED; k=8 **not run** (infeasible here) | **8 to 11** |

The ⟨2,2,1⟩ format is the existing validation case (MC 4).

No format has MC strictly below its bilinear rank. For the three small formats MC equals the
bilinear rank. ⟨1,2,4⟩, ⟨1,3,3⟩ and ⟨2,2,3⟩ remain open between the bounds in the last column.

The sym22 circuit that the exact search found is not bilinear: its first gate is a11·(a12+b11).
A bilinear algorithm with 6 products also exists (`bilinear_sym22.py`). The comm22 circuit that the
search found happens to be bilinear: every gate is a form in A times a form in B.

## What is proved, format by format

* **sq22.** Write A = [[a,b],[c,d]]. Then (A²)₁₁ = a + bc, (A²)₁₂ = b(a+d), (A²)₂₁ = c(a+d), and
  (A²)₂₂ = (A²)₁₁ + a + d, using a² = a. The three listed targets are independent modulo the affine
  functions, so rem = 3 and MC ≥ 3 by N2. The products bc, b(a+d), c(a+d) give 3. This case is
  trivial; it is in the table because the task asked for it. Over polynomials, the same map
  needs a² and d² as products. So x² = x helps here, but only in this trivial way. There is no
  bilinear rank to compare with.
* **comm22.** Over F₂ the entries satisfy (AB+BA)₂₂ = (AB+BA)₁₁. The other three entries are independent.
  * Lower bound: both methods refute k = 4.
  * Upper bound: the 5-gate circuit found (`results/circuit_comm22_5_exact.txt`) is bilinear.
  * Hence MC = quadratic complexity = bilinear rank = 5. The bilinear rank lower bound comes from
    MC ≥ 5, since every bilinear algorithm is a circuit.
* **sym22.**
  * Lower bound: both methods refute k = 5.
  * Upper bound: three 6-gate circuits.
    * The exact search found one with mixed gates (`results/circuit_sym22_6_exact.txt`).
    * The SAT method found one.
    * `bilinear_sym22.py` constructs a bilinear 6-product algorithm (`results/circuit_sym22_6_bilinear.txt`).
  * Hence MC = bilinear rank = 6. The bilinear lower bound again comes from MC ≥ 6.
* **⟨1,2,4⟩.**
  * k ≤ 6 is refuted by method (B): every one of the 195 cubes has a checked proof.
  * Method (A) refutes only k ≤ 5.
  * So 7 ≤ MC ≤ 8, where 8 comes from the products a_k b_kj.
  * The bilinear rank is 8. Flattening with the 8 b-variables on one side gives image
    span{a_k ⊗ c_j}, which has dimension 8.
  * k = 7 is open (see "What could not be done").
* **⟨1,3,3⟩.**
  * k ≤ 5 is refuted by (B), and k ≤ 4 by (A).
  * The bound MC ≥ 6 also follows from MC(⟨1,2,3⟩) = 6 (README §7). Setting a₃ = 0 in a circuit
    for ⟨1,3,3⟩ gives a circuit for ⟨1,2,3⟩ with no more AND gates. So the new runs only re-check
    known ground.
  * 6 ≤ MC ≤ 9. The bilinear rank is 9, by flattening as above.
* **⟨2,2,3⟩.**
  * k ≤ 7 is refuted by both methods, so 8 ≤ MC ≤ 11. Restriction to ⟨2,2,2⟩ gives only MC ≥ 7.
  * Upper bound: Strassen's 7 products for the first two columns of B, plus a_i1·b_13 and a_i2·b_23
    for i = 1, 2 (`results/circuit_mm223_11_strassen.txt`, written by hand). The exact search also
    completed this from the 9 products fixed (`results/circuit_mm223_11_p9.txt`).
  * Bilinear rank: 11. The lower bound is Hopcroft and Kerr (1971), as cited in
    `research/mm/paper-mc222/main.tex` (open question 2: "Hopcroft and Kerr give an algorithm with 11
    multiplications and prove that 11 are needed without commutativity"). It is not re-derived here.
  * Whether MC = 11 is open.

## Symmetry groups (N3), checked by computer in both programs

For every group below, the generators are linear and invertible, and f ↦ f∘g maps A + T onto itself.
This is checked on truth tables in Rust (`check_symmetry`) and in Python (`orbits_formats.py`).
The two programs use different generating sets of the same group. Python enumerates the whole
group, and checks its order, when it is small enough. Rust and Python give identical lists of
representatives and orbit sizes (`run_formats.sh` diffs them).

| problem | group | order | planes | orbits |
|---|---|---|---|---|
| `mm223` | (A,B) ↦ (P A Q⁻¹, Q B R⁻¹), P,Q ∈ GL₂, R ∈ GL₃ | 6048 (enumerated) | 174 251 | 159 |
| `mm124` | (a,B) ↦ (a Q⁻¹, Q B R), Q ∈ GL₂, R ∈ GL₄ | 120 960 (enumerated) | 174 251 | 54 |
| `mm124x` | the above, and B ↦ B + D(a) where column j of D(a) is S_j a, S_j symmetric 2×2 | 120 960 · 2¹² (not enumerated) | 174 251 | 13 |
| `mm133` | (a,B) ↦ (a Q⁻¹, Q B R), Q, R ∈ GL₃ | 28 224 (enumerated) | 2 794 155 | 260 |
| `mm133x` | the above, and B ↦ B + D(a), S_j symmetric 3×3 | 28 224 · 2¹⁸ (not enumerated) | 2 794 155 | 24 |
| `sq22` | A ↦ P A P⁻¹, A ↦ Aᵀ | 12 (enumerated) | 35 | 9 |
| `sym22` | (A,B) ↦ (P A Pᵀ, P⁻ᵀ B P⁻¹), (A,B) ↦ (B,A) | 12 (enumerated) | 651 | 82 |
| `comm22` | (A,B) ↦ (PAP⁻¹, PBP⁻¹); (Aᵀ,Bᵀ); (B,A); (A+B,B); A ↦ A + ℓ·I for ℓ = b11, a21 (Rust: a12) | not enumerated | 10 795 | 45 |

**The "x" groups.** The substitution b_kj ↦ b_kj + Σ_l (S_j)_kl a_l, with S_j symmetric, adds
aᵀ S_j a to c_j. In the Boolean model this sum is Σ_k (S_j)_kk a_k, because a_k² = a_k and the
off-diagonal terms cancel in pairs. So it is affine, and A + T is preserved. These maps are
symmetries of the Boolean problem only, not of the polynomial one, and N3 needs nothing more.

* They cut the roots from 54 to 13 for ⟨1,2,4⟩ and from 260 to 24 for ⟨1,3,3⟩.
* Rust uses 2 generators of this kind: b11 += a1, and (b11 += a2, b21 += a1). The other
  generators of the group move them around.
* Python uses every elementary S, for every column.
* Both give the same 13 and 24 orbits.

For ⟨2,2,3⟩ no such substitution exists: working through the conditions on b_kj ↦ b_kj + ℓ(A) forces ℓ = 0.

For mm222 and mm123, `orbits_formats.py` reproduces `plane_orbits.txt` and `plane_orbits_mm123.txt` exactly.

## Lemmas

N1, N2 and H hold unchanged; the proofs in README §2 do not use the format.

* rem(A) = number of targets: 3 for `sq22`, 3 for `comm22`, 4 for `sym22`, 4 for `mm124`,
  3 for `mm133` and 6 for `mm223`. All programs check that the targets are independent modulo
  the affine functions.
* For sq22 and comm22 one entry is dropped because it is dependent: (A²)₂₂ = (A²)₁₁ + a + d, and
  [A,B]₂₂ = [A,B]₁₁. `verify_circuit.py` asserts both identities at every input.
* The SAT cubes are (orbit representative) × (helper set H, |H| = k − rem), all C(k, k−rem) sets.

## Method (A) for more than 8 inputs: `src/bin/mcwide/`

`src/main.rs` is limited to n ≤ 8 (256-bit truth tables, u8 linear forms). sq22, comm22 and
sym22 are new arms of `problem()` in `src/main.rs`; nothing else in that file changed.

For n = 10 and 12 there is a new binary, `mcwide`. It is the same algorithm, with these changes:

* truth tables have 64·W bits, where W is a compile-time constant (one module per W, via
  `include!`) and W = 2ⁿ/64;
* linear forms are u16;
* the problems are defined in `problems.rs`, with one generic ⟨p,m,q⟩ builder.

**Compression.** Inside the reducer and helper enumerations, vectors are replaced by their bits
at the pivot positions of a fully reduced echelon basis of the span they lie in. That span is:

* for reducers, the pairwise products reduced modulo S+T;
* for helpers, the products reduced modulo S, together with T reduced modulo S.

This map is linear and injective on that span. So kernels, the S+T test and the deduplication
by residue are exactly the same; `--no-compress` turns it off.

**Validation.**

* `mcwide mm123 5` gives, for each of the 51 roots, the same plane, verdict, number of states and
  number of helpers as `results/exact_mm123_k5_orbits.log`. Wall time: 656 s on 2 threads,
  shared machine.
* `mm222 5 --no-orbits` gives 10975 states and `mm123 4 --no-orbits` gives 10935, both as in README.md.
* With compression on and off, roots 0, 1 and 3 of mm123 k=5 give identical counts.

**Results.**

* k = rem + 1 (only the first gate is a helper): refuted for mm124x (k=5, 15 states), mm223
  (k=7, 163 states) and mm133x (k=4, 24 states). Without orbits, over all 174 251 planes,
  mm124 k=5 (174 551 states, 113 s) and mm223 k=7 (174 671 states, 105 s) are also refuted.
* With the first products fixed, the search completes 8-, 9- and 11-gate circuits
  (`results/circuit_mm124_8_p4.txt`, `circuit_mm133_9_p6.txt`, `circuit_mm223_11_p9.txt`).

**Not feasible here: k = rem + 2.** For n = 10 one helper is enumerated over 4^m pairs (m = 11 to
16), and each of the ~10⁶ resulting states needs a reducer test over 2^m elements.

* mm124x k=6: roots 0 and 1 had not finished after 20 min (uncompressed); root 12 had not finished
  after 5 min (compressed).
* The estimate is ≥ 1 h per root for ⟨1,2,4⟩ k=6, and much more for ⟨2,2,3⟩ k=8 (159 roots) and
  ⟨1,3,3⟩ k=5 (n = 12).
* So at that level only method (B) was run.

**Out of memory, once.** One exploratory run, `mm223 11` with only Strassen's 7 products fixed,
leaves 2 helpers to enumerate at m = 17. Its hash table ran out of memory, and the kernel killed a
process of another user of the machine. The helper enumeration has no memory cap. Run only
cases where rem = remaining budget, or few helpers at small m.

## Method (B): `gen_cnf.py` arms and `run_sat_formats.py`

* `gen_cnf.py` and `verify_circuit.py` have new arms for all six problems. They are written
  separately: generic ⟨p,m,q⟩ in `verify_circuit.py`, explicit lambdas in `gen_cnf.py`.
* `run_sat_formats.py <cadical> <lrat-check> <problem> <k> [workers]` is `run_sat_mm123.py`
  parametrised by problem. A trailing "x" selects the roots of the larger group; the CNF is that of
  the base problem. For every cube it generates the CNF, runs CaDiCaL 2.1.3 with text LRAT, checks
  the proof with lrat-check, records the sha256 and size of the CNF and the LRAT proof, and deletes
  both. It is resumable, and at the end it checks that every cube is present, UNSAT and VERIFIED.

**Validation of the new encodings (SAT models decoded, then accepted by `verify_circuit.py`):**

* sq22 k=3 with H = ∅;
* sym22 k=6 with H = {0,1};
* comm22 k=5 with H = {0,1};
* mm124 k=8 from scratch with H = {0,1,2,3}: 115 s, a non-bilinear circuit (`results/circuit_mm124_8_sat.txt`).

**Determinism and a negative test.** The cube mm124x k=6, root 0, H = {0,1} was regenerated. Its
CNF and LRAT sha256 match the recorded line. The same proof with its last 200 bytes removed gives
`c NOT VERIFIED`.

**Timings.** The machine was shared with other jobs: load average about 8 on 4 cores, so CPU
shares were 40–60 %.

| run | cubes | solver | check | LRAT total | largest |
|---|---|---|---|---|---|
| comm22 k=4 | 180 | 12.5 s | 17.6 s | 81 MB | 1.4 MB |
| sym22 k=5 | 410 | 10.8 s | 23.6 s | 65 MB | 0.9 MB |
| mm124x k=5 | 65 | 17.1 s | 17.5 s | 146 MB | 6.3 MB |
| mm124x k=6 | 195 | 769.5 s | 179.7 s | 2.44 GB | 89 MB |
| mm133x k=4 | 96 | 86.7 s | 75.8 s | 744 MB | 19.6 MB |
| mm133x k=5 | 240 | 1413.6 s | 373.9 s | 7.19 GB | 152 MB |
| mm223 k=7 | 1113 | 1675.0 s | 1120.1 s | 4.73 GB | 79 MB |
| sq22 k=2 (one plain formula) | 1 | <0.1 s | <0.1 s | 24 kB | |

## What could not be done, and why

* **⟨1,2,4⟩, k = 7** (3 helpers; 13 × 35 cubes). This is the case that would settle MC = 8.
  * Hard cubes, solved without a proof (wall time on the shared machine):
    * plane (1,4), H = {0,1,3}: UNSAT in 476 s;
    * plane (1,4), H = {0,1,2}: unfinished after 7 min;
    * roots 0 and 1, H = {0,1,2}, with LRAT: unfinished after 17 min, with proofs already over
      1.0 GB each and still growing.
  * With about 5 GB of free disk and two or more such proofs in flight, the run would fill the disk.
    The CPU time would be tens of hours. It was stopped and nothing was recorded.
* **⟨2,2,3⟩, k = 8** (2 helpers; 159 × 28 = 4452 cubes).
  * Sample cubes without proof, wall time on the shared machine:
    * H = {0,1}: 427 s (root 0), 510 s (root 79), 388 s (root 158);
    * H = {0,2}: 329 s (root 158);
    * H = {0,3}: 85 s (root 0);
    * H = {0,5}: 18 s (root 79).
  * The estimate is ≥ 15 min per root, i.e. ≥ 40 core-hours before proof writing and checking.
    It was not run.
  * k = 9 and 10 (3 and 4 helpers) are far beyond that.
* **⟨1,3,3⟩, k = 6..8** (3 to 5 helpers, n = 12). Sample: root (1,8), H = {0,1,2}, k = 6:
  UNSAT in 841 s without proof. That is one of the 24 × 20 = 480 cubes of k = 6, and among the hardest kind. Not run.
* **Method (A) at 2 helpers for n ≥ 10:** see above.

Nothing is claimed for these cases. The statements in the table are exactly the refutations listed.

## Re-running

```
./run_formats.sh [ext_dir]          # quick: everything above except the infeasible runs
./run_formats.sh [ext_dir] full     # also tries mm124x k=7, mm223 k=8, mm133x k=6 (see above: do not, on this machine)
target/release/mcwide <problem> <k> [--orbits-only] [--no-orbits] [--no-compress] [--prefix ..] [--threads N]
python3 orbits_formats.py <problem> ...        # writes plane_orbits_<problem>.txt
python3 run_sat_formats.py <cadical> <lrat-check> <problem> <k> [workers]
python3 compare_formats.py                     # rerun vs results/: same cubes, same CNF and LRAT sha256
```

`run_formats.sh` assumes CaDiCaL rel-2.1.3 and lrat-check are built in `ext_dir`, as `run_all.sh`
builds them.

**Re-running the old cases.** After all additions, the quick parts of `run_all.sh` were rerun
(log `out/fmt/quick_validation_run_all.log`, not kept in git):

* the validation table, with 10975 states for `mm222 5 --no-orbits`;
* the same mm222 7-AND circuit;
* the SAT validation cases;
* `plane_orbits.txt` and `plane_orbits_mm123.txt` byte-identical;
* mm123 k=4;
* the sha256 of two regenerated mm222 k=6 CNFs, equal to `results/sat_k6_results.tsv`.

## Records in `results/`

* `sat_<problem>_k<k>_results.tsv`: one line per cube, with verdict, check result, times, and the
  size and sha256 of the CNF and of the LRAT proof. Present for comm22 k4, sym22 k5, mm124x k5,
  mm124x k6, mm133x k4, mm133x k5 and mm223 k7.
* `sat_sq22_k2.txt`: the sha256 of the single CNF and its LRAT proof.
* `exact_<problem>_k<k>.log`: the per-root logs of method (A). `exact_wide_mm123_k5_validation.log` is the `mcwide` rerun of mm123 k=5.
* `circuit_*`: every circuit listed above. All are accepted by `verify_circuit.py` on all inputs
  (`python3 verify_circuit.py results/circuit_*`).

## Trust base

It is as in README §5, with these additions:

* the new arms of `src/main.rs`, `gen_cnf.py` and `verify_circuit.py`;
* `src/bin/mcwide/` for method (A) when n > 8;
* `orbits_formats.py` and `run_sat_formats.py` for method (B);
* for the comm22 and sym22 bilinear-rank statements, the circuit files checked by `verify_circuit.py`.

The Hopcroft–Kerr rank 11 of ⟨2,2,3⟩ is cited, not checked. No result is used.
