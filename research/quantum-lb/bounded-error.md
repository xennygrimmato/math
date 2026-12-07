# Bounded error for the quantum row-C bound: best regime, a matching barrier, and a PCP route

Companion to `notes.md` (the exact / `2^{-δℓ}` theorem) and `sim-ceiling.md`. Logarithms base 2.
`λ := log(1/η)` always denotes the error exponent, so error `η = 2^{-λ}`.

Qualifiers that apply to every positive statement here, as in `notes.md`: **conditional on the
exact-amplitude hypothesis (H_A) of the claimed 2026 ETH refutations; infinitely often; existential
ε; description-bounded (`≤ 2^{ℓ^{0.8}}`); a lower bound AGAINST Clifford+T circuits counted by
two-qubit gates, NOT a BQP/classical separation.**

Status labels: **proved** = complete proof on paper here (plus, where marked, a Lean check of the
arithmetic); **proof sketch** = argument given, details not all written; **conjecture / open** = not
proved. Nothing here is machine-checked beyond the arithmetic lemmas of
`lean/EthFollowup/Quantum/BoundedError.lean` (§10).

---------------------------------------------------------------------------------------------------

## 0. Outcome: (b) + (c). Bounded error is NOT reached.

**(b) Best intermediate regime (Theorem B, proved, conditional on (H_A)).** There is one absolute
`ε > 0` such that for every error exponent `λ(ℓ) ≥ 4` (computable in `poly(ℓ)` time) and every `N`
there is `ℓ ≥ N` for which no Clifford+T circuit with at most

```
        ε · min(λ(ℓ), ℓ) · √log ℓ  −  ℓ        two-qubit gates
```

and description `≤ 2^{ℓ^{0.8}}` computes `L_0 ∩ {0,1}^ℓ` with error `≤ 2^{-λ(ℓ)}`. The bound is
**superlinear iff `λ = ω(ℓ/√log ℓ)`**, at least linear iff `λ ≥ (2/ε)·ℓ/√log ℓ`, and **empty** (the
method proves nothing, not even `Ω(ℓ)`) when `λ = O(ℓ/√log ℓ)`. That covers error `2^{-ℓ^c}` for
`c < 1`, error `1/poly`, and constant error. The `notes.md` theorems are the cases `λ = ℓ` and
`λ = δℓ`. This also corrects the last sentence of `notes.md` §6: the bound does not "degrade to the
trivial `Ω(ℓ)` only as the error approaches a constant". It drops to about linear at error
`2^{-Θ(ℓ/√log ℓ)}` and vanishes below that.

**(c) Obstruction (Theorem C, proved in a named verifier model).** Call a verifier **single-sum**
if it reads the guessed witness `W` only through outcomes of runs of `W`, through one exact sum over
all clauses of a per-clause polynomial of per-literal degree `d` (`d` = runs of `W` per literal), and
through any decision rule applied to that number. Every verifier in `notes.md` and in Theorem B has
this form. Any single-sum verifier that is correct for error `η` needs

```
        d  ≥  log(K − 1) / log(4/η),
```

where `K` is the size of a set of clause-disjoint critical variables (`K = 2^{u−O(1)}` on the
natural instances). Each run costs a full copy of `W`, and the engine runs in
`2^{O(G/√log G)}`. Together these mean that within this class **Theorem B is optimal up to the
constant `ε` and the additive `ℓ`**. For constant error the evaluated circuit would need
`Ω(n)·s ≥ Ω(n²)` two-qubit gates. That requires an amplitude engine of rate `2^{O(√G)}`, far
beyond (H_A).

**What bounded error would need.** Either:

- **(P) a gap.** A succinct PCP for `NTIME[2^n]` with constant queries, constant soundness gap,
  `2^{O(n)}` proof length and a clause encoder of `o(n√log n)` reversible gates. Theorem P (proved,
  conditional on that open hypothesis) then gives bounded error at the full `εℓ√log ℓ`. All known
  succinct PCPs have `poly(n)`-size verifiers.
- **A non-black-box use of `W`.** We found none.
- **A much faster engine.**

The obstruction is not quantum. A bounded-error Clifford+T bound for `L_0` would give the same bound
against bounded-error **randomized classical** circuits (Proposition R), and the classical algorithmic
method meets the identical sum-versus-max problem there. We found no ω(ℓ) bounded-error
randomized-circuit lower bound for `E^NP`, conditional or not. Unconditionally, superlinear (indeed
`n^k`, every `k`) bounded-error quantum circuit lower bounds are known for **PP** (Aaronson; Yirka,
§8). So the open case is specifically `E^NP` / the algorithmic method, not bounded-error quantum
lower bounds in general.

---------------------------------------------------------------------------------------------------

## 1. Setup (recap; pointers)

Notation from `notes.md` §1–3:

- `L* ∈ NTIME[2^n] \ NTIME[2^{γn}]` (Žák).
- `x ↦ E_x`, the JMV clause encoder: `2^u` clauses, `2^v` variables, `u = n + O(log n)`,
  `v ≤ a_1 n`, `ℓ = n + v ≤ a n`.
- `W(i) := K(xi)`, the guessed witness circuit, with `p_W(i) = Pr[W(i) = 1]`.
- For clause `j` with literals `t = 1,2,3` on variables `y_t(j)`,
  `q_t(j) := Pr[literal t false under a run of W]`.

With three disjoint copies, `p_D(j) = q_1 q_2 q_3` (`Detector.lean: det_prob_par3`). The EPR sum
makes `Σ_j p_D(j)` one amplitude (`RowCCircuit.lean: rowC_sum_eq_amplitude`). The engine
`amplitude_TM_rate'` evaluates it exactly in `⌊C·2^{C(G+2)/√log(G+2)}⌋` steps.

Rounding: `a_W(i) := [p_W(i) ≥ 1/2]`. A verifier is **rounding-certifying** for error `η` if it
satisfies two conditions:

- **(Sound)** acceptance implies that `a_W` satisfies `φ_x`;
- **(Comp)** it accepts every `W` that computes some satisfying assignment `a*` with error `≤ η` on
  every variable.

(Comp) must hold for every such `W` because the contradiction hypothesis supplies some unknown
correct circuit. Every verifier in `notes.md` is rounding-certifying. The exact verifier is too:
`Σ p_D = 0` forces a literal true with probability 1, so its 1/2-rounding is satisfied.

---------------------------------------------------------------------------------------------------

## 2. Where exactness is used, and why no exact-zero test survives error (item 1)

**Exactly one place uses exactness: completeness.** Soundness (`notes.md` §3;
`det_soundness`, `rowC_soundness`) holds for an **arbitrary** `W` and never uses exactness. The
completeness step `p_{W_0}(i) ∈ {0,1} ⇒ p_D(j) = 0 ∀j ⇒ Σ_j p_D(j) = 0` (`det_completeness`,
`det_sum_pD_eq_zero_iff`) is the only use.

With error `η > 0`, a correct `W_0` gives `p_D(j) ≤ η` (the true literal errs with probability
`≤ η`, the other factors are `≤ 1`). So `0 ≤ Σ_j p_D(j) ≤ 2^u η`, generically `> 0`.

**Proposition Z (proved). No exact-zero test survives any positive error.** Let `F(W)` be any
polynomial in the real and imaginary parts of the matrix entries of a black-box `W`. This covers
every amplitude of a circuit that calls `W` and `W†` as subroutines. Suppose the test "accept iff
`F(W) = 0`" accepts every Clifford+T `W` that computes `a*` with error `≤ η`, where `η > 0`. Then it
also accepts some `W` whose rounding violates a clause, so it is not rounding-certifying.

*Proof.* Let `y` be a critical variable of `a*`, i.e. `a*` satisfies some clause `j_0` only through
the literal on `y`. Let `W_U` be an exact circuit for `a*` followed by a single-qubit unitary `U` on
the output, applied only when the input is `y` (one multi-controlled gate; black-box, so size is
irrelevant). Then `U ↦ F(W_U)` is a real polynomial in the entries of `U ∈ SU(2)`, hence real
analytic on the connected manifold `SU(2)`.

The exactly synthesizable Clifford+T unitaries are dense in `SU(2)`. Those within operator distance
`√η` of `1` give error `≤ η` at `y` and are accepted, so `F` vanishes on a dense subset of an open set
of `SU(2)`. By continuity it vanishes on that open set, and by analyticity on all of `SU(2)`. In
particular `F(W_X) = 0` for `U = X`. But `W_X` outputs `¬a*(y)` deterministically, its rounding
violates `j_0`, and it is accepted. ∎

Consequence: with error, the test must be a **threshold/gap** test "`S(W)` small vs `S(W)` large".
That leads straight to the sum-versus-max issue of §3 and §6. With only the exact amplitude machine,
a gap version of the detector is the following.

- *Soundness, any `W`:* some clause has all three literals false with probability `≥ 1/2` each, so
  `Σ_j p_D(j) ≥ 1/8` (the `notes.md` §6 bound with `k = 1`).
- *Completeness:* `Σ_j p_D(j) ≤ 2^u η`.

Separating these needs `η < 2^{-u-3}`, i.e. `λ > u + 3 ≈ n`. That is exactly the `δ = 1` corner of
the small-error theorem. Anything weaker needs amplification (§3) or a gap in `φ_x` (§5).

---------------------------------------------------------------------------------------------------

## 3. Theorem B: the full error/size trade-off (item 2), proved

**Amplifier.** Use `d` independent runs of `W` per literal position. The detector `D_d` on basis
`|j⟩` performs these steps:

1. Apply the encoder `Ê_x` (`c_E n` two-qubit gates).
2. For each `t ∈ {1,2,3}` and each `r ≤ d`: fan out `y_t` into a fresh input register (`v` CNOTs),
   run a fresh copy of `W` (`≤ s` two-qubit gates), and compute the literal-false bit (`O(1)`).
3. AND the `3d` literal-false bits into the detector qubit (`O(d)` gates; garbage is allowed
   because the reflection `D_d†·CNOT·D_d` uncomputes it).

Since the copies act on disjoint registers on a basis input, `Pr[detector = 1 | j] = Π_t q_t(j)^d =
p_D(j)^d`. This is the `k`-fold power of `notes.md` §6, which the referee's numerical `k = 2`
power-sum check confirmed.

As in `notes.md` §2, `Q := Σ_j p_D(j)^d = 2^u ⟨Φ,0,1|E⊗I|Φ,0,0⟩` is one exact amplitude of a circuit
with `G ≤ 3·twoCount(D_d) + 1 + 2u` two-qubit gates (machine-checked ceiling `3G+1`), where

```
twoCount(D_d) ≤ c_E n + 3d(s + v + c_0).
```

**Test.** Accept iff `Q < 8^{-d}`. This is an exact comparison: `Q` is a real element of
`Z[√2]/2^{h'}`, and the decision is integer arithmetic.

- **Soundness (any `W`).** If `φ_x` is unsatisfiable, `a_W` violates some `j_0`, and each
  `q_t(j_0) ≥ 1/2`. So `Q ≥ p_D(j_0)^d ≥ 8^{-d}` and the verifier rejects.
- **Completeness (a correct `W`, error `≤ 2^{-λ}`).** Every `p_D(j) ≤ 2^{-λ}`, so
  `Q ≤ 2^u 2^{-λd}`, which is `< 8^{-d}` iff `u + 3d < λd`.

Take

```
d := ⌊u/(λ − 3)⌋ + 1      (λ ≥ 4)
```

(Lean: `be_and_copies`).

**Budget.** For `λ ≥ 4` we have `λ − 3 ≥ λ/4`, so `d ≤ 1 + 4u/λ`. For large `n`, `u ≤ 2ℓ`. Hence

```
d · min(λ, ℓ) ≤ min(λ, ℓ) + 4u·min(λ,ℓ)/λ ≤ ℓ + 8ℓ = 9ℓ .
```

Assume `s + v ≤ ε·min(λ,ℓ)·√log ℓ` (i.e. `s ≤ ε·min(λ,ℓ)√log ℓ − v`, with `v ≤ ℓ`). Then
`d(s+v) ≤ 9εℓ√log ℓ`, and

```
G ≤ 81·ε·ℓ√log ℓ + c_1·n        (the d·c_0, c_E n, 2u terms are O(n)).
```

This is exactly the shape of `QLBArith.rate_exponent_le` (`K = 81`). For `8·C·81·a·ε ≤ γ` it gives
`C(G+2)/√log(G+2) ≤ (γ/2)·n` from some `n` on. The side condition holds at `G ≥ 2u`
(`QLBArith.side_condition`; `G` only grew). The guess and build cost `2^{O(ℓ^{0.8})}·d`.

Total nondeterministic time `< 2^{γn}`, so `L* ∈ NTIME[2^{γn}]`, contradicting Žák. **`ε` depends
only on `C`, `a`, `γ = 1/2`, not on `λ`**, and `L_0` is fixed before `ε`. ∎ (Theorem B,
**proved**, conditional on (H_A); it is the `notes.md` §6 argument with `k` made a function of
`λ`, plus the uniform budget above.)

**Trade-off table** (`ε` absolute; the lower bound is on two-qubit gates; "nothing" means the
method's verifier circuit already exceeds the budget for `s = 0`):

| error `η`                   | `λ`             | copies `d` per literal | lower bound from Thm B                  | superlinear? |
|-----------------------------|-----------------|------------------------|-----------------------------------------|--------------|
| `0` (exact)                 | `∞`             | 1                      | `εℓ√log ℓ − ℓ`                          | yes          |
| `2^{-ℓ}`                    | `ℓ`             | `≤ 2`                  | `εℓ√log ℓ − ℓ`                          | yes          |
| `2^{-δℓ}`                   | `δℓ`            | `≤ 1 + 4/δ`            | `εδ·ℓ√log ℓ − ℓ`                        | yes          |
| `2^{-ℓ/r}`, `r = o(√log ℓ)` | `ℓ/r`           | `Θ(r)`                 | `ε ℓ√log ℓ / r − ℓ`                     | yes          |
| `2^{-ℓ/(log ℓ)^{1/4}}`      | `ℓ/(log ℓ)^{1/4}` | `Θ((log ℓ)^{1/4})`   | `Θ(ℓ (log ℓ)^{1/4})`                    | yes          |
| `2^{-Kℓ/√log ℓ}`, `K>2/ε`   | `Kℓ/√log ℓ`     | `Θ(√log ℓ / K)`        | `≥ (εK − 1)ℓ` (linear)                  | no           |
| `2^{-ℓ^c}`, `c < 1`         | `ℓ^c`           | `Θ(ℓ^{1−c})`           | nothing                                 | —            |
| `1/poly(ℓ)`                 | `Θ(log ℓ)`      | `Θ(ℓ/log ℓ)`           | nothing                                 | —            |
| `1/3`                       | `log 3`         | majority: `Θ(ℓ)`       | nothing                                 | —            |

(For `η ≥ 1/16` the AND amplifier is replaced by majority-of-`m`. Soundness still gives `≥ 1/2`
per literal for odd `m`. Completeness gives `≤ (4η(1−η))^{m/2}`, so `m = Θ(u/(1/2−η)²)`. It is
"nothing" either way.)

**Numerical check of the copy counts** (scratch script, exact rationals for small cases; `n = 1000`,
`u = 1010`, `ℓ = 2000`):

| regime                    | `λ`    | `d` (AND) | `m` (majority) | barrier lower bound `d ≥` (Thm C, `K = 2^{u−2}`) |
|---------------------------|--------|-----------|----------------|-------------------------------------------------|
| `2^{-ℓ}`                  | 2000   | 1         | 3              | 1                                               |
| `2^{-ℓ/4}`                | 500    | 3         | 5              | 3                                               |
| `2^{-ℓ/√log ℓ}`           | 604    | 2         | 5              | 2                                               |
| `2^{-√ℓ}`                 | 44.7   | 25        | 49             | 22                                              |
| `ℓ^{-2}`                  | 21.9   | 54        | 103            | 43                                              |
| `1/3`                     | 1.58   | —         | 11923          | 305                                             |

Also verified numerically: the Chernoff tail `Pr[Bin(m,η) ≥ (m+1)/2] ≤ (4η(1−η))^{m/2}` (exact
rationals, `η ∈ {1/3,1/4,1/10,1/100}`, `m ≤ 101`), majority soundness `≥ 1/2` for `q ≥ 1/2`, and
`T_d(2/η−1) ≤ (4/η)^d`. AND and the barrier agree to within an additive constant in the denominator
(`λ − 3` vs `λ + 2`). At constant error, majority is about 40× off the Chebyshev lower bound, but
both are `Θ(u)`.

**Check of `notes.md` §6's trade-off.** Its claims check out: "error `2^{-ℓ/r}` ⇒ `k = Θ(r)` and a
bound `Ω(ℓ√log ℓ/r)`, superlinear while `r = o(√log ℓ)`" is the `λ = ℓ/r` row, with `k ≤ 1 + 4r`.
The final clause "degrading to the trivial `Ω(ℓ)` only as the error approaches a constant" is
**wrong**. The bound is already about `ℓ` at `r ≈ ε√log ℓ`, i.e. error `2^{-Θ(ℓ/√log ℓ)}`, and for
larger `r` the method yields nothing. Suggested wording for the paper: "…superlinear while
`r = o(√log ℓ)`; at `r = Θ(√log ℓ)` it is linear, and for error `2^{-o(ℓ/√log ℓ)}` (in particular
`2^{-ℓ^c}`, `1/poly`, constant) the method gives no bound."

---------------------------------------------------------------------------------------------------

## 4. Rounding via the algebraic structure of Clifford+T probabilities (item 3)

**Proposition G (proved; arithmetic core in Lean). Probability gap.** Let `C` be a Clifford+T
circuit with `h` gates of type `H` or `CH`, on a basis input. Every outcome-event probability
`p` of `C` satisfies one of:

```
p = 0    or    p ≥ 4^{-h}.
```

*Proof.* Each amplitude is `N/√2^h` with `N ∈ Z[ω]`, `ω = e^{iπ/4}` (scale `H`, `CH` by `√2`;
`√2 = ω − ω³`). Hence `p = Σ |N|²/2^h ∈ (Z[ω] ∩ R)/2^h = Z[√2]/2^h`. Write `2^h p = a + b√2`,
`a, b ∈ Z`.

Let `σ ∈ Gal(Q(ω)/Q)` be `ω ↦ ω³`, so `σ(√2) = −√2`. The Galois group is abelian, so `σ` commutes
with complex conjugation, and `σ(U)σ(U)^* = σ(UU^*) = 1`: the **entrywise-conjugated circuit
`σ(C)` is again unitary** (`H ↦ −H`, `T ↦ diag(1,ω³)`, `S ↦ S†`, `CS ↦ CS†`, `CH ↦` controlled
`−H`). Therefore `p' := σ(p) = (a − b√2)/2^h = Σ|σ(N)|²/2^h` is the same event's probability under
`σ(C)`, so `0 ≤ p' ≤ 1`.

If `p ≠ 0` then `a² − 2b²` is a nonzero integer (√2 is irrational). So `|p|·|p'| ≥ 4^{-h}`, and
`|p'| ≤ 1` gives `p ≥ 4^{-h}`. ∎

Lean: `be_norm_ne_zero`, `be_abs_mul_conj_ge_one`, `be_prob_gap`. The unitarity of `σ(C)` is
argued above, not formalised. Exact check (scratch script): 300 random Clifford+T circuits
(`H,T,S,CNOT,CS,CH`, 2–4 qubits) in exact `Z[ω]` arithmetic. In all of them `Σ|N|² = Σ|σ(N)|² = 2^h`,
`p' ∈ [0,1]`, and every nonzero `p ≥ 4^{-h}`. (The Galois-conjugate-unitarity device is standard in
spirit, cf. Kuperberg's use of Galois conjugation for quantum-circuit gaps; we did not find this
exact statement and do not claim novelty.)

**When rounding applies.** The test "a probability known to be within `η` of a value in a discrete
set with gap `> 2η` can be decided exactly" applies here in exactly one way: the set
`{0} ∪ [4^{-h}, 1]`. **Corollary.** A circuit whose total `H`/`CH` count is `h` and whose error is
`< 4^{-h}` is exact. So for circuits with `h(ℓ)` Hadamard-type gates, error `< 4^{-h(ℓ)}` is ruled
out at the **full exact rate** `εℓ√log ℓ`, even when `λ = 2h ≪ ℓ/√log ℓ`, where Theorem B is empty.

This is a genuine but narrow gain.

- `H` gates are free in our model, so `h` is unconstrained (up to `2^{ℓ^{0.8}}`).
- Each Toffoli costs two `H`, so `h`-bounded circuits have small multiplicative complexity. The
  corollary is a bound against a restricted class.
- It never touches bounded error: a bounded-error circuit is not exact.

The quantities the verifier actually sees (`Σ_j p_D(j)` or `Q`) are not near any known discrete
target in the completeness case. Their value is anywhere in `[0, 2^u η]`, so no further rounding is
available.

---------------------------------------------------------------------------------------------------

## 5. Theorem P: bounded error from a near-linear-size succinct PCP (proved, conditional on an open hypothesis)

**Hypothesis (H_PCP[q, ρ]).** For every `L ∈ NTIME[2^n]` there is a poly-time map from `x` to a
reversible Clifford+T circuit `Ê_x`. On basis input `|j⟩` (`j ∈ {0,1}^u`, `u = O(n)`) it outputs the
`q` variable names `y_1(j),…,y_q(j) ∈ {0,1}^v` (`v ≤ a n`) and a predicate `P_j : {0,1}^q → {0,1}`,
from a fixed finite list, with three properties:

- (i) **perfect completeness**: `x ∈ L ⇒` some `π ∈ {0,1}^{2^v}` satisfies all `P_j`;
- (ii) **soundness gap**: `x ∉ L ⇒` every `π` violates `≥ ρ·2^u` of the constraints;
- (iii) **near-linear encoder**: `twoCount(Ê_x) = o(n√log n)`.

**Theorem P (proved, conditional on (H_A) and (H_PCP[q,ρ]) with `q = O(1)`, `ρ = Ω(1)`).**

Define `L_0^P` from the lex-first satisfying proof `π*` exactly as `L_0` is defined from `w*`. It is
in `E^NP` by the same bit-by-bit argument (`notes.md` §1, Lemma 3.2).

For every constant `η < 1/2` there is `ε > 0` such that for every `N` there is `ℓ ≥ N` with no
Clifford+T circuit of error `≤ η`, `≤ εℓ√log ℓ` two-qubit gates and description `≤ 2^{ℓ^{0.8}}`
computing `L_0^P` at length `ℓ`.

*Proof.* Use a majority of `m` (odd) runs per query position, and let `p_D(j) := Pr[P_j(b_1..b_q)
= 0]`, where `b_t` is the `t`-th majority. Compute the **average** `A := 2^{-u}Σ_j p_D(j)` as one
amplitude (EPR + reflection, as in §3). Accept iff `A < ρ·2^{-q}`.

- *Soundness (any `W`, `x ∉ L*`).* The rounding `a_W` violates `≥ ρ2^u` constraints. For each such
  `j`, the `q` majority blocks are independent and each equals `a_W(y_t)` with probability `≥ 1/2`
  (odd `m`). So `p_D(j) ≥ 2^{-q}` and `A ≥ ρ2^{-q}`.
- *Completeness (correct `W`).* `p_D(j) ≤ q·β^m` with `β = 2√(η(1−η)) < 1`. So `A ≤ qβ^m < ρ2^{-q}`
  once `m > log(q2^q/ρ)/log(1/β)`, which is a **constant**.

Lean: `be_gap_sum_ge`, `be_sum_le_card_mul`, `be_gap_separates`.

Budget: `G ≤ 3(o(n√log n) + q·m·(s + v + c_0)) + 1 + 2u`. Take `s ≤ εℓ√log ℓ`. Then
`s + v ≤ 2εℓ√log ℓ` for large `ℓ`, and the encoder term is `≤ εℓ√log ℓ` eventually. So
`G ≤ (6qm + 3)·ε·ℓ√log ℓ + c_1 n`, which has the shape of `QLBArith.rate_exponent_le` with
`K = 6qm + 3`. The `√log` cancels as before, and `ε = Θ(1/(qm))`. ∎

**Status of (H_PCP): open as far as we found.**

- Quasi-linear PCPs for `NTIME(T)` with polylog-time verifiers exist [BGH+05, Mie09]. Their clause
  circuits are `NC¹`/`poly(n)` size (JMV state that the previous best clause circuit was `NC¹`,
  from [BGH+05]). So their encoders have `poly(n) ≫ n√log n` gates.
- Ben-Sasson–Viola [BV14] get projection queries with constant soundness but **`poly(n)` queries**.
  They state that a constant-query version with projection queries is unclear.
- JMV [JMV15] get `NC⁰` clause circuits (`O(n)` gates) but **no gap** (plain 3-SAT, `ρ = 2^{-u}`).
  They also raise, as open, an easy-witness lemma for linear-size circuits.
- (H_PCP) asks for both at once.

Note that Theorem P needs only an *additive approximation* of `A`. This is the classical pattern of
Williams' CAPP theorem [Wil10/13] and of Chen–Williams' PCPP connection [CW19]: approximate circuit
analysis implies lower bounds via PCPs. Those results live at **polynomial** scale, where `poly(n)`
PCP verifiers are affordable. At the fine-grained `n√log n` scale of row C they are not, and that is
the precise point where bounded error breaks.

A partial gap would give a partial result. With `ρ = 2^{-u/r}` and `q = O(1)`, `m = Θ(u/r)`, and the
bound becomes `≈ ε r √log ℓ`, which interpolates between Theorems B and P.

---------------------------------------------------------------------------------------------------

## 6. Theorem C: the degree barrier for single-sum verifiers (item 5), proved in a named model

**Model (single-sum, classical post-processing of independent runs).** For each clause `j` the
verifier fixes a real polynomial `H_j(q_1,q_2,q_3)` of degree `≤ d` in each argument. It computes
`S(W) := c + Σ_j H_j(q_1(j),q_2(j),q_3(j))` exactly, and accepts iff `S(W) ∈ A` for an
**arbitrary** set `A ⊆ R` (exact arithmetic is allowed to exploit anything).

Any detector that makes `d` independent runs of `W` per literal and post-processes the outcome bits
classically has this form, with `H_j` = probability that the post-processing flags clause `j`. This
covers the `notes.md` verifiers (exact: `d = 1`, `A = {0}`; small-error: AND, threshold), Theorem B
(AND / majority / any threshold-of-runs), and weighted variants. `W` is a black box: its runs at
variable `y` are i.i.d. bits with `Pr[1] = p_W(y)`, and any `p_W ∈ [0,1]^{2^v}` is allowed.

**Instance property.** `φ` has a satisfying `a*` and a set `Y` of `K` variables such that:

- no two variables of `Y` lie in a common clause, and no clause repeats a variable;
- each `y ∈ Y` is **critical**: some clause is satisfied by `a*` only through the literal on `y`.

Example: `∧_{j<K} (y_j ∨ ¬z_j ∨ ¬z'_j)` with `a* ≡ 1`. On tableau-type 3-CNFs like JMV's, one
expects `K = 2^{u−O(1)}` (bounded occurrence plus most computed bits critical). That is plausible
but **not verified for JMV**, so the statement below is per-instance.

**Theorem C (proved).** If a single-sum verifier is rounding-certifying for error `η ∈ (0,1/2)` on
such an instance, then

```
T_d(2/η − 1) > K − 1,   hence   d > log(K − 1) / log(4/η).
```

*Proof.* Let `W^e` (for `e ∈ [0,1]^Y`) err with probability `e_y` at each `y ∈ Y` and be exact
elsewhere. Literal false-probabilities are affine in `e_y` (`e_y` or `1 − e_y`). Because the
variables of `Y` are clause-disjoint,

```
S(W^e) − S(W^0) = Σ_{y∈Y} h_y(e_y),
```

where `h_y` is a univariate polynomial of degree `≤ d` with `h_y(0) = 0`.

Let `[m_y, M_y] := h_y([0,η]) ∋ 0`, `osc_y := M_y − m_y`, and `R_y := Σ_{z≠y} osc_z`.

- *(Comp)*: every `W^e` with `e ∈ [0,η]^Y` is accepted. So the **interval**
  `I_A := S(W^0) + Σ_y [m_y, M_y] ⊆ A`.
- *(Sound)*: for each `y`, `W^e` with `e_y = 1` and `e_z ∈ [0,η]` for `z ≠ y` has a rounding that
  violates `y`'s critical clause, so it is rejected. So `I_B(y) := S(W^0) + h_y(1) + Σ_{z≠y}[m_z,M_z]`
  is disjoint from `A`.

Hence `I_A ∩ I_B(y) = ∅`, i.e. `h_y(1) ∉ [m_y − R_y, M_y + R_y]`, so `|h_y(1)| > R_y`
(`be_interval_sep`). Chebyshev's inequality outside an interval (for `deg p ≤ d`,
`|p(x)| ≤ max_{[−1,1]}|p|·|T_d(x)|` for `|x| ≥ 1`, applied on `[0,η] → [−1,1]`) gives
`|h_y(1)| ≤ osc_y·T_d(2/η−1)`, since `|h_y| ≤ osc_y` on `[0,η]` because `h_y(0) = 0`.

So `R_y < osc_y·T_d(2/η−1)` for all `y`, and `be_min_ratio` / `be_barrier_core` give
`K − 1 < T_d(2/η−1) ≤ (4/η)^d`. ∎

The Lean file checks the combinatorial core (`be_interval_sep`, `be_min_ratio`, `be_barrier_core`)
with the Chebyshev bound as a hypothesis. The Chebyshev bound itself is classical and is not
formalised.

**Tightness.** The AND amplifier of Theorem B has `d = ⌊u/(λ−3)⌋ + 1`. Theorem C with
`K = 2^{u−O(1)}` gives `d > (u − O(1))/(λ + 2)`. So **the per-literal degree is `Θ(u/λ)` and
Theorem B's verifier is optimal in this class** (up to the additive constants; at constant `η` up to
a constant factor).

**Consequence for the method.** Each run of `W` is a copy with `s` two-qubit gates, so the evaluated
circuit has `G ≥ 3d·s`. The only time bound we have for the evaluation is (H_A):
`2^{CG/√log G} ≤ 2^{γn}`. Hence `d·s ≤ O(n√log n)` and

```
s ≤ O(λ · √log ℓ)       for every single-sum verifier.
```

That is Theorem B's bound. For constant `η`, `d = Ω(n)`, so `G = Ω(n·s) ≥ Ω(n²)`. To get a bound of
`s = n·f(n)`, one would need an amplitude engine of rate `2^{R(G)}` with `R(n²f) ≤ γn`, i.e.
`R(G) ≲ γ√(G/f)`: a `2^{O(√G)}`-type strong simulation of Clifford+T circuits. That is far stronger
than (H_A)'s `2^{G/√log G}`. Nothing in the refutations claims it, and it would, for instance, count
3-CNFs with `O(n)` clauses in `2^{O(√n)}` time.

**Extensions, proof sketches only:**

- *Coherent use of `W`* (amplitude amplification, QSP inside the detector). Along the family
  `W_θ := R_y(θ)` at `y`, the per-clause quantity is a trigonometric polynomial of degree `≤ d` in
  `θ`, with `e = sin²(θ/2)`. Substituting `x = tan(θ/4)` makes it `(1+x²)^{-2d}` times a polynomial
  of degree `≤ 4d`. The same argument with Chebyshev on `x ∈ [0, tan(θ_η/4)]` gives
  `d ≥ log(K−1)/(2·log(C/η))` for an absolute `C`. So coherence saves at most a factor about 2.
- *Splitting the clause sum into `2^b` separately evaluated blocks* (`b < γn` to stay in budget)
  with AND-of-block-thresholds. If `Y` can be chosen inside one block, then
  `d ≥ (u − b − O(1))/log(4/η) ≥ ((1−γ)n − O(1))/log(4/η)`. This is a constant-factor gain only.
- *Several single sums with a joint rule.* Not covered: the images are connected sets in `R^T`, but
  disjointness need not be witnessed by one coordinate. Open whether this helps; we see no
  mechanism.

**What the barrier does not cover.** Verifiers that use the *description* of `W` (white-box), and
verifiers that do not pass through a sum over clauses of the run statistics. Like the barriers of
our engine-barrier paper (hexagon 2611.00149), it is a barrier for a named model, not for all
algorithms.

---------------------------------------------------------------------------------------------------

## 7. Proposition R: the obstruction is already classical (proved)

A randomized `B_2` circuit `R(z, ρ)` with `g` gates and error `η` can be simulated by a Clifford+T
circuit with `≤ 9g` two-qubit gates and the same error:

- each random bit is `H|0⟩` (one-qubit, free);
- each fan-in-2 gate is computed reversibly into a fresh ancilla with at most one Toffoli and three
  CNOTs;
- each Toffoli is 6 CNOTs plus one-qubit `H`, `T`, `T†`;
- fan-out is free (controls are not consumed).

The output distribution is identical. Hence **a bounded-error Clifford+T bound `s(ℓ)` for `L_0`
implies a bounded-error randomized `B_2` bound `s(ℓ)/9`.**

Classically the same wall appears. Adleman's derandomization (majority over `O(ℓ)` fixed random
strings) turns row C's deterministic `εℓ√log ℓ` into a randomized bound of only `O(√log ℓ)`. The
algorithmic-method verifier for a guessed randomized circuit faces the identical sum-versus-max
problem of Theorem C, with a `#SAT` engine in place of the amplitude engine. We found no ω(ℓ)
bounded-error randomized circuit lower bound for any `E^NP` language, conditional or unconditional.
A quantum bounded-error result would therefore also be new classically, and must solve a classical
problem first. We do not claim this is a formal barrier. It locates the difficulty.

---------------------------------------------------------------------------------------------------

## 8. Literature (item 4; web search 2026-12-07; public terms only)

- **Unconditional bounded-error quantum lower bounds exist for PP.** Aaronson, *Oracles are subtle
  but not malicious* (CCC 2006, arXiv:cs/0504048): PP has no quantum circuits of size `n^k` for any
  fixed `k`. Yirka, *Even quantum advice is unlikely to solve PP* (arXiv:2403.09994, ToC 2025):
  corrected proof, extending to quantum advice (BQP/qpoly, bounded error). Since `PP ⊆ P^{PP} ⊆
  E^{PP}`, **`E^{PP}` contains languages with no bounded-error quantum circuits of size `n^k`,
  unconditionally**. This shows that a "bounded error is hard for quantum lower bounds" barrier
  cannot be true in general. The open case is `E^NP` (and the `ℓ√log ℓ` scale) via the algorithmic
  method.
- **Algorithmic method with approximation needs PCPs.** Williams, *Improving exhaustive search
  implies superpolynomial lower bounds* (STOC 2010, SICOMP 2013): non-trivial CAPP (additive
  approximate counting) ⇒ `NEXP ⊄ P/poly`. Chen–Williams, *Stronger connections between circuit
  analysis and circuit lower bounds, via PCPs of proximity* (CCC 2019): approximate analysis ⇒ lower
  bounds via PCPPs. These are the precedent for §5. They work at polynomial scale, where `poly(n)`
  PCP verifiers are affordable.
- **Succinct PCP verifier complexity.**
  - BGH+05 (*Short PCPs verifiable in polylogarithmic time*) and Mie09 (constant-query PCPPs):
    polylog-time verifiers, i.e. `poly(n)`-size clause circuits (`NC¹`).
  - Ben-Sasson–Viola, *Short PCPs with projection queries* (ICALP 2014, ECCC TR14-017): constant
    soundness, `2^n poly(n)` length, but `poly(n)` queries. Constant-query projection is left
    unclear.
  - Jahanjou–Miles–Viola, *Local reductions* (ICALP 2015, arXiv:1311.3171): `NC⁰` clause circuits
    for 3-SAT (no gap). Easy-witness for linear-size circuits is left open.

  No construction meeting (H_PCP) was found.
- **Randomized / ACC / THR.** In the superpolynomial-scale results, majority amplification and
  approximation are absorbed by the circuit class or by polynomial slack: Williams `NEXP ⊄ ACC⁰`;
  Murray–Williams `NQP ⊄ ACC⁰` (STOC 2018); `ACC∘THR` extensions; Chen–Lyu–Williams almost-everywhere
  (FOCS 2020); and 2408.16406 (`E^NP ⊄ GCC⁰`). None works at near-linear size, and none treats
  quantum or randomized general circuits at the `ℓ√log ℓ` scale.
- **Quantum algorithms ⇒ lower bounds.** Arunachalam–Grilo–Gur–Oliveira–Sundaram (FOCS 2021,
  arXiv:2012.01920): lower bounds on classical classes from quantum learning. Chia–Chou–Zhang–Zhang
  (ITCS 2022): MQCSP. Already in `notes.md` §7, and neither gives bounded-error gate-count bounds
  for `E^NP`.
- Checked and not relevant: Chukhin–Gajulapalli–Golovnev–Mihajlin, arXiv:2611.07972 (Nov 2026),
  Boolean/arithmetic dichotomies via PIT. No randomized or quantum circuits.

---------------------------------------------------------------------------------------------------

## 9. What I tried that failed

1. **Exact-zero test with an error-η witness.** It fails for every `η > 0` (Proposition Z: a
   polynomial test vanishing on all η-correct witnesses vanishes on a flipped one).
2. **Raw powers `Σ_j p_D(j)^k` without amplification** (`notes.md` §6). It needs `η < 1/8`, and
   even then `k = Θ(u/λ)`.
3. **Majority-then-sum, or any threshold-of-runs amplifier.** It works, but costs `d = Θ(u/λ)` runs
   per literal. This is Theorem B, and Theorem C shows the cost is forced in the single-sum class.
4. **Optimising the amplifier polynomial** (Chebyshev-type instead of majority). It changes only
   constants. The Chebyshev growth `T_d(2/η−1) ≤ (4/η)^d` is exactly what Theorem C uses.
5. **Coherent amplification inside the detector** (amplitude amplification / QSP). It saves at most
   a factor about 2 in degree (§6, sketch).
6. **Splitting the clause sum into `2^b` blocks, evaluated separately.** The budget forces
   `b < γn`, so each block still has `2^{(1−γ)n}` clauses. Constant-factor gain only.
7. **Using nondeterminism to skip clauses** (guess the block that matters). Soundness is universal
   over branches, so every branch must vouch for all clauses. No gain.
8. **Rounding via `Z[√2]/2^h` discreteness.** It gives only the `0`-vs-`≥4^{-h}` gap
   (Proposition G). `h` is unconstrained (free Hadamards), and the verifier's sums have no discrete
   completeness target. It yields the narrow `h`-bounded corollary and nothing at bounded error.
9. **Postselection / exact ratios of amplitudes** (the PostBQP = PP power of an exact engine). A
   postselected probability is a ratio of two clause-sums, not a sum of per-clause ratios. The
   threshold must act inside the sum, so this does not help.
10. **A gap from the JMV formula itself.** Tableau-style 3-CNFs are typically violated by a single
    clause under the honest rejecting computation (`ρ ≈ 2^{-u}`), so there is no free gap. Cheap
    gap creation (duplicating clauses, direct products) improves `ρ` only linearly in the cost.
    Real gap amplification is PCP machinery with `poly(n)` encoders.
11. **Converting the bounded-error circuit into an exact one cheaply.** No general exactification of
    quantum circuits is known (cf. EQP vs BQP). Adleman-style fixing of randomness does not apply to
    quantum superpositions, and classically it costs a factor `ℓ` (Proposition R).
12. **Using the `δ`-form or the side-condition-free form of the engine.** It changes nothing. The
    `√log` cancellation is what buys superlinearity, and it is already fully used in Theorem B.

---------------------------------------------------------------------------------------------------

## 10. Lean (`lean/EthFollowup/Quantum/BoundedError.lean`, Mathlib only)

The file is sorry-free. `#print axioms` gives `{propext, Classical.choice, Quot.sound}` for all 11
results (`BoundedErrorAxioms.lean`). It was compiled with the repository recipe
(`research/ports/lean`, Lean v4.36.0 toolchain, temporary `_qb_be` dir, deleted afterwards).

| Lean name                    | statement                                                                     | role       |
|------------------------------|-------------------------------------------------------------------------------|------------|
| `be_conj_mul`                | `(a+b√2)(a−b√2) = a²−2b²`                                                      | §4         |
| `be_norm_ne_zero`            | `a+b√2 ≠ 0 ⇒ a²−2b² ≠ 0` (via irrationality of `√2`)                           | §4         |
| `be_abs_mul_conj_ge_one`     | `a+b√2 ≠ 0 ⇒ |a+b√2|·|a−b√2| ≥ 1`                                              | §4         |
| `be_prob_gap`                | `p=(a+b√2)/2^k ≠ 0`, `|p'| ≤ 1 ⇒ |p| ≥ (1/4)^k`                                 | Prop. G    |
| `be_and_copies`              | `u+3k < λk ⇒ 2^u((1/2)^λ)^k < (1/8)^k`                                         | Thm B      |
| `be_gap_sum_ge`, `be_sum_le_card_mul`, `be_gap_separates` | gap-threshold separation                        | Thm P      |
| `be_interval_sep`            | `h ∉ [m−S, M+S]`, `m≤0≤M`, `S≥0 ⇒ S < |h|`                                     | Thm C      |
| `be_min_ratio`               | `Σ_{z≠y} osc z < osc y·R ∀y ⇒ #s − 1 < R`                                      | Thm C      |
| `be_barrier_core`            | assembled barrier core, Chebyshev growth as hypothesis                         | Thm C      |

Not formalised: the Chebyshev extremal inequality, the unitarity of the Galois-conjugate circuit,
the circuit semantics of the amplified detector, and the Žák assembly.

---------------------------------------------------------------------------------------------------

## 11. Status summary

| claim                                                                         | status                                            |
|-------------------------------------------------------------------------------|---------------------------------------------------|
| Theorem B (error `2^{-λ}` ⇒ no `ε·min(λ,ℓ)√log ℓ − ℓ` circuits, ε uniform)    | **proved**, conditional on (H_A); arithmetic partly Lean |
| `notes.md` §6 trade-off numbers                                               | confirmed; last clause corrected (§3)             |
| Proposition Z (no exact-zero test with error)                                 | **proved** (black-box `W`)                         |
| Proposition G (`p = 0` or `p ≥ 4^{-h}`) and the `h`-bounded corollary         | **proved**; core in Lean; exact numeric check     |
| Theorem P (bounded error from (H_PCP))                                        | **proved conditional on (H_A) + (H_PCP)**; (H_PCP) **open** |
| Theorem C (degree barrier, single-sum model)                                  | **proved** (per instance; Chebyshev imported); core in Lean |
| `K = 2^{u−O(1)}` for JMV formulas                                             | **conjecture** (plausible, unverified)            |
| Coherent and block-split extensions of Theorem C                              | **proof sketch**                                   |
| Proposition R (quantum bound ⇒ randomized classical bound)                    | **proved** (simple simulation)                     |
| Bounded-error (or `2^{-ℓ^c}`, `1/poly`) ω(ℓ) bound for `L_0`                   | **not achieved; open**                             |

No class separation is claimed anywhere in this note.
