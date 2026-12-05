# A superlinear two-qubit-gate lower bound for E^NP against Clifford+T circuits

Verdict, proof, gate counts, time-budget arithmetic, novelty, and Lean needs.

Status of this note: **research analysis, on paper only, not claimed, not machine-checked.** It
builds on two results of this repository that *are* machine-checked (standard axioms, fresh
`leanchecker` replay) and conditional on the claimed 2026 ETH refutations: the classical "row C"
circuit lower bound (`circuit-note/main.tex`, `enp_not_size_n_sqrt_log`) and the exact-amplitude
theorem (`quantum-note/main.tex`, `amplitude_TM`, `amplitude_TM_rate`, `amplitude_TM_rate'`). It
inherits their conditionality. Logarithms are base 2.

---------------------------------------------------------------------------------------------------

## 0. VERDICT: CORRECT

The candidate theorem is correct, with the honest framing the task demanded. The exact (zero-error)
case is clean and goes through with a one-shot verifier (a single exact amplitude, tested against
`0`). The small-error case goes through with `k = O(1/δ)` parallel copies and a threshold test
`Σ_j p_D(j)^k < 8^{-k}`. The method provably **cannot** reach bounded (constant) error: amplification
blows up the two-qubit-gate count by a factor `~ℓ`, which pushes the verification exponent from
`O(εℓ)` to `O(εℓ²)` and destroys the time budget.

It is a lower bound **against quantum circuits** counted by their two-qubit gates — not a separation
of BQP from any classical class. `L_0` is a *classical* `E^NP` language; the statement is that even
quantum (Clifford+T) circuits need `≈ ℓ√log ℓ` two-qubit gates to compute it. The time-budget
arithmetic — the step flagged as most likely to break — checks out, and the reason it checks out is
a clean numeric margin: the ancilla/description budget exponent `0.8` sits below the amplitude
theorem's side-condition exponent `0.9`, and the `√log ℓ` in the gate count is exactly cancelled by
the `/√log G` in the amplitude theorem's rate.

### The theorem that is actually proved

Let `L_0 ∈ E^NP` be the row-C language (Williams' greedy lex-first-witness language of
`circuit-note/main.tex` §3.1 / Anthropic's `CircuitLowerBound.L0`; a classical language). A
*Clifford+T circuit* is over the gate set `G = {H,T,T†,S,S†,X,Z} ∪ {CNOT,CZ,CS,SWAP,CH}`; it has
some number `G` of two-qubit gates (any connectivity), arbitrarily many one-qubit gates and ancillas.
"Circuit `K` computes `L_0` at length `ℓ` with error `η`" means: `K` takes an `ℓ`-bit classical input
`z`, has a designated output qubit, and for every `z ∈ {0,1}^ℓ`, `Pr[K(z) outputs L_0(z)] ≥ 1-η`
(for `η = 0`, the output is deterministic and equals `L_0(z)`).

> **Theorem (exact case; on paper, conditional on (H_A)).** There is `ε > 0` such that for every `N`
> there is `ℓ ≥ N` for which **no** Clifford+T circuit with at most `⌊εℓ√log ℓ⌋` two-qubit gates and
> total description length at most `2^{ℓ^{0.8}}` computes `L_0 ∩ {0,1}^ℓ` with **zero** error.

> **Theorem (small-error case; on paper, conditional on (H_A)).** For every `δ ∈ (0,1]` there is
> `ε > 0` such that for every `N` there is `ℓ ≥ N` for which **no** Clifford+T circuit with at most
> `⌊εℓ√log ℓ⌋` two-qubit gates and total description length at most `2^{ℓ^{0.8}}` computes
> `L_0 ∩ {0,1}^ℓ` with error at most `2^{-δℓ}` on every input.

Here `(H_A)` is the Turing-machine form of Anthropic's `#3`-SAT engine used in `circuit-note`, in the
guise of the exact-amplitude machine `amplitude_TM_rate'` built on it. `ε` is existential with no
numerical value (the engine constant `C` is existential), the bound holds infinitely often, and
everything is conditional on the refutations, still under review.

### Honest caveats (to be stated prominently in any writeup)

1. **Against quantum circuits, NOT a separation.** `L_0` is classical and sits in `E^NP`. The
   theorem says quantum circuits do not help for it (they still need `≈ ℓ√log ℓ` two-qubit gates). It
   does **not** separate BQP, BQL, or BQE from any classical class, and must not be written as if it
   did. The hard language is the same one whose *classical* circuits row C lower-bounds; we extend the
   adversary from `B_2` circuits to Clifford+T circuits, at the same rate.
2. **Not bounded error.** The error budget is `2^{-δℓ}` (for the `δ` tied to the chosen `ε`); the
   exact case is error `0`. Constant error `1/3` is provably out of reach for this method (§6).
3. **Mild model restriction.** One-qubit gates and ancillas are free only up to total circuit
   *description length* `≤ 2^{ℓ^{0.8}}`. This is generous (a circuit with `≤ εℓ√log ℓ` two-qubit
   gates can only meaningfully entangle `O(εℓ√log ℓ)` qubits; idle one-qubit-only ancillas factor
   out), but circuits with astronomically many gates/ancillas (description `> 2^{ℓ^{0.8}}`) are not
   ruled out. The bound serves the nondeterministic guess (which must be `2^{o(n)}` bits) and the
   amplitude machine's side condition.
4. **Infinitely often, existential ε, galactic constants, conditional.** As in row C.

---------------------------------------------------------------------------------------------------

## 1. The imported facts (pinned to the sources)

**Row-C setup** (`circuit-note/main.tex` §2–3; Žák `imp:hier`, JMV `imp:jmv`, Williams Lemma 3.2):
- Fix `γ < 1`. `L* ∈ NTIME[2^n] \ NTIME[2^{γn}]` (Žák's nondeterministic time hierarchy).
- JMV local reduction of `L*`: a poly-time map `x ∈ {0,1}^n ↦ E_x`, a classical circuit
  `E_x : {0,1}^u → {literals}` with `≤ d·n` gates over `B_2`, every output bit a depth-`O(1)`
  decision tree in the bits of `j`. `E_x(j)` lists the three variables `y_1,y_2,y_3 ∈ {0,1}^v` and
  signs `σ_1,σ_2,σ_3` of clause `j` of a `3`-CNF `φ_x` with `2^u` clauses on variable set `{0,1}^v`;
  `u = n + O(log n)`, `v ≤ a_1 n`; `x ∈ L* ⟺ φ_x satisfiable`.
- `ℓ(n) := n + v(n) ≤ a·n` with `a = max(2, 1+a_1)`; `ℓ` strictly increasing.
- `L_0` = strings `xi` (`|x|=n`, `i ∈ {0,1}^v`) with `φ_x` satisfiable and `w*(x)_i = 1`, where
  `w*(x)` is the lex-first satisfying assignment. `L_0 ∈ E^NP` (Lemma 3.2; **unchanged** — a classical
  language). Size function `s(ℓ) := ⌊ε ℓ √log ℓ⌋`.

**Exact-amplitude engine** (`quantum-note/main.tex` thm:main; Lean `QTheorem.lean`, `QRate.lean`).
One deterministic Turing machine, for a circuit `Cir` over `G` with `G = twoCount(Cir)` two-qubit
gates and `hcount(Cir) = k` the number of `H,CH` gates, on input word `circCode(Cir,x,y)` of length
`L`, outputs integers `a_0,a_1,a_2,a_3` with
`⟨y|Cir|x⟩ = (a_0 + a_1 ω + a_2 ω² + a_3 ω³)/√2^{k}`, `ω = e^{iπ/4}`, **exactly**, within:
- `amplitude_TM_rate'`: `⌊C·2^{C(G+2)/√log(G+2)}⌋` steps, **provided** `log(L+2) ≤ (G+2)^{9/10}`;
- `amplitude_TM_rate`: `⌊C·2^{C·G/√log(G+2)}·(L+2)^{C(G+2)^{1/15}}⌋` steps, for every circuit;
- `amplitude_TM` (δ-form): `⌊C·2^{δG}·(L+2)^C⌋` steps, for every `δ>0`.

The output is an exact element of `Z[ω]/√2^k`; `{1,ω,ω²,ω³}` is a `Q`-basis of `Q(ω)` (min. poly
`x^4+1`), so the amplitude is `0` **iff** `a_0=a_1=a_2=a_3=0`, an exact decidable test. Crucially the
rate exponent is `G/√log G`, **not** `δG`: this is the form we must use (the `δ`-form alone gives
`2^{δG} = 2^{δ·Θ(εℓ√log ℓ)}`, which exceeds `2^{γn}` because of the stray `√log ℓ`).

`G` is closed under dagger: `H,X,Z,SWAP,CH` self-inverse, `T↔T†`, `S↔S†`, `CNOT,CZ` self-inverse,
and `CS† = CS·CZ ∈ G`. So for any circuit `D` over `G`, `D†` is a circuit over `G` with
`twoCount(D†) ≤ twoCount(D)` (CS†=CS·CZ at worst doubles the CS gates; still `O(·)`).

---------------------------------------------------------------------------------------------------

## 2. The reduction and the gate counts (Obligation 1)

Assume, for contradiction, there is `N` such that for every `ℓ ≥ N`, `L_0 ∩ {0,1}^ℓ` is computed by
some Clifford+T circuit `K` with `≤ s(ℓ)` two-qubit gates and description `≤ 2^{ℓ^{0.8}}`
(zero error for the exact case; error `≤ 2^{-δℓ}` for the small-error case).

Take `n` large with `ℓ := ℓ(n) ≥ N`, and `x ∈ {0,1}^n`. The nondeterministic verifier:

**(1) Guess** the description of a circuit `K` on `ℓ` input qubits with `≤ s(ℓ)` two-qubit gates
(`≤ 2^{ℓ^{0.8}}` bits of nondeterminism = `2^{o(n)}`). Hardwire the first `n` input qubits to the
basis state `|x⟩`; the result is the **witness circuit** `W`, `W(i) := K(xi)`, on the `v`-bit index
register (plus ancillas), with `≤ s(ℓ)` two-qubit gates. (Fixing basis inputs adds no gate.) Write
`p_W(i) := Pr[W(i) outputs 1] ∈ [0,1] ∩ Z[ω]/√2^{·}`.

**(2) Build the detector** `D` (a reversible/quantum circuit over `G`), on registers:
`|j⟩` (index, `u` qubits) · three disjoint work registers for the three copies of `W` · a detector
qubit · the amplitude trick's ancilla. On basis `|j⟩`:
- apply the **reversible encoder** `Ê_x` (a Toffoli/CNOT realization of the classical `E_x`), producing
  the basis values `y_1,y_2,y_3` (and signs) on three name-subregisters: `O(n)` two-qubit gates;
- apply **three independent copies** of `W`, copy `t` on `|y_t⟩` with fresh ancillas: `3·s(ℓ)` two-qubit
  gates (disjoint registers, so the joint output is the product state `W|y_1⟩⊗W|y_2⟩⊗W|y_3⟩`);
- compute, from the three output bits and the signs, the three literal-false indicators
  `[literal_t false]` (CNOTs with `σ_t`, `O(1)` gates) and AND them into the detector qubit
  ("all three literals false" = "clause `j` violated"): `O(1)` two-qubit gates.

So `twoCount(D) = 3s(ℓ) + O(n)`.

**The clause-acceptance probability is a single amplitude.** Let `M` be the projector onto detector
`= 1`. Appending a fresh ancilla and
`E := D† · CNOT_{det→anc} · D`, a direct expansion gives the standard "reflection" identity
```
⟨j,0,1| E |j,0,0⟩  =  Pr[detector = 1 on input |j⟩]  =  p_D(j),
```
because `D|j,0⟩|0⟩_anc = Σ_z c_z |z⟩|0⟩`, the CNOT maps this to `Σ_z c_z |z⟩|z_det⟩`, `D†` sends it
back, and overlap with `⟨j,0|⊗⟨1|` collects `Σ_{z: z_det=1} c_z·⟨j,0|D†|z⟩ = Σ_{z:z_det=1}|c_z|² =
p_D(j)`. So `p_D(j)` is one exact amplitude of the Clifford+T circuit `E`, with
`twoCount(E) = 2·twoCount(D) + 1 = 6s(ℓ) + O(n)`. (The sketch's "`9s`" is the same count under a
looser accounting that also internally uncomputes one copy of `W`; `D†` makes internal uncomputation
unnecessary, so `6s` is the lean count. The exact constant only rescales `ε` and is immaterial.)

**Summing over all `2^u` clauses is still ONE amplitude** (essential — iterating over the `2^u`
clauses would cost `2^{n}·2^{O(εn)} = 2^{(1+O(ε))n} ≥ 2^{γn}`, busting the budget). Add `u` EPR
pairs: `|Φ⟩ = 2^{-u/2} Σ_j |j⟩_A|j⟩_B` (`u` Hadamards + `u` CNOTs; the CNOTs are `u = O(n)` two-qubit
gates, Hadamards free). Then
```
Σ_j p_D(j)  =  2^u · ⟨Φ,0,1| (E ⊗ I_B) |Φ,0,0⟩,
```
one exact amplitude of a Clifford+T circuit with **`G := 6s(ℓ) + O(n)`** two-qubit gates. Since
`s(ℓ) = εℓ√log ℓ ≥ ℓ ≥ n` for large `ℓ`, `G = Θ(εℓ√log ℓ)` (the `O(n)` is lower order). Run
`amplitude_TM_rate'`, decode the exact integers, test the amplitude `= 0`.

**Accept iff `Σ_j p_D(j) = 0`.**

---------------------------------------------------------------------------------------------------

## 3. Soundness for ANY guessed circuit (Obligation 2 — the heart)

`p_D(j) = ∏_{t=1}^3 Pr[literal t is false under copy t]`, a product of three probabilities because
the three copies act on disjoint registers on a product basis input `|y_1⟩⊗|y_2⟩⊗|y_3⟩` (the `y_t`
are definite after the reversible `Ê_x` on basis `|j⟩`; the EPR sum is linear in `j`). Everything is
an exact dyadic in `Z[ω]/√2^{·}`, so "`Pr[...] = 0`" and "`= 1`" are well-defined and exactly
computable.

Define the classical assignment `a(i) := [ p_W(i) = 1 ]` (a well-defined bit; we never compute it for
all `i` — the single amplitude does all the work). For an **arbitrary** guessed `W`:

- **`p_D(j) = 0 ⟹ clause j is satisfied by a`, and some literal is forced true with probability `1`.**
  `p_D(j) = 0` iff some factor `Pr[literal t false] = 0`, i.e. that literal is true with probability
  exactly `1`. For a **positive** literal (`σ_t = 1`): true w.p. 1 means `p_W(y_t) = 1`, so
  `a(y_t) = 1`, literal satisfied. For a **negative** literal (`σ_t = 0`): true w.p. 1 means
  `Pr[W(y_t)=0] = 1`, i.e. `p_W(y_t) = 0`, so `a(y_t) = 0`, literal satisfied. In both signs the
  forced literal is satisfied by the **same** one-sided definition `a(i)=[p_W(i)=1]`, and the two
  forcings (`p_W=1` vs `p_W=0`) can never collide on one variable. This is what makes the one-sided
  `a` airtight for arbitrary `W`.

Hence `Σ_j p_D(j) = 0 ⟺ ∀j: p_D(j) = 0 ⟹ a satisfies every clause of φ_x ⟹ φ_x satisfiable ⟹
x ∈ L*`. This is the soundness direction, valid for **every** guessed `W` (no unitarity/decomposition
assumption; just that `W` is some circuit so `p_W(i)` is a well-defined exact probability).

- **Completeness** uses the assumed correct exact circuit `K_0` (exists by the contradiction
  hypothesis): `W_0(i) = K_0(xi)` computes `w*(x)_i` with `p_{W_0}(i) ∈ {0,1}`. If `x ∈ L*` then
  `w*` satisfies `φ_x`; for every clause `j` some literal is true under `w*`, and with `p_{W_0} ∈
  {0,1}` that literal has `Pr[false] = 0`, so `p_D(j) = 0` for all `j`, so `Σ_j p_D(j) = 0`: the
  branch guessing `K_0` accepts.
- Conversely if `x ∉ L*`, `φ_x` is unsatisfiable, so for **every** `W` the assignment `a` fails some
  clause `j_0` (all three literals false under `a`): positive-false means `a(y_t)=0`, `p_W(y_t)<1`,
  `Pr[false] = 1-p_W > 0`; negative-false means `a(y_t)=1`, `p_W(y_t)=1`, `Pr[false]=p_W=1>0`. All
  three factors `> 0`, so `p_D(j_0) > 0`, so `Σ_j p_D(j) > 0`: every branch rejects.

So `∃ accepting branch ⟺ x ∈ L*`. (The asymmetry — a satisfied negative literal of a *non*-exact `W`
with `0 < p_W < 1` can leave `p_D(j) > 0` — only affects branches with incorrect `W`, which
completeness does not use.)

---------------------------------------------------------------------------------------------------

## 4. The time budget (Obligation 3 — the step most likely to break; it does not)

Everything runs on a **classical** nondeterministic machine: it guesses a classical *description* of a
quantum circuit and then runs the *deterministic* exact-amplitude TM. The quantum circuit is never
executed quantumly. So the class arithmetic is identical to row C.

Write `G = 6s(ℓ)+O(n) = Θ(εℓ√log ℓ)`, and `L` = length of `circCode(E,·,·)` = `Θ(#qubits·#gates)`.
The circuit `E` may use up to `2^{ℓ^{0.8}}` ancillas and one-qubit gates (the guessed description
budget), so `#qubits, #gates ≤ 2^{O(ℓ^{0.8})}` and
```
L ≤ 2^{O(ℓ^{0.8})},     log(L+2) = O(ℓ^{0.8}).
```

**Side condition** `log(L+2) ≤ (G+2)^{9/10}`:
```
(G+2)^{9/10} = Θ( (εℓ√log ℓ)^{9/10} ) = Θ( ε^{9/10} · ℓ^{9/10} · (log ℓ)^{9/20} ),
log(L+2)     = O( ℓ^{8/10} ).
```
Because `8/10 < 9/10`, `ℓ^{8/10} = o(ℓ^{9/10})`, so `log(L+2) ≤ (G+2)^{9/10}` for all large `ℓ`
(even with fixed small `ε`). **This is exactly why the ancilla/description budget is `2^{ℓ^{0.8}}`:
the `0.8` sits below the `0.9` of the side condition.** `amplitude_TM_rate'` applies.

**Amplitude running time** `⌊C·2^{C(G+2)/√log(G+2)}⌋`. With `G = Θ(εℓ√log ℓ)`:
```
log(G+2) = log ℓ + log(ε√log ℓ) + O(1) = (log ℓ)(1 + o(1)),
√log(G+2) = (√log ℓ)(1 + o(1)),
(G+2)/√log(G+2) = Θ( εℓ√log ℓ / √log ℓ ) = Θ(εℓ).
```
**The `√log ℓ` of the gate count is cancelled by the `/√log G` of the rate.** So the amplitude step
costs `2^{Θ(C ε ℓ)} = 2^{O(εℓ)} = 2^{O(εn)}` (`ℓ ≤ an`). The guess (`2^{O(ℓ^{0.8})}`) and the
build (`poly(2^{ℓ^{0.8}}) = 2^{O(ℓ^{0.8})}`) are `2^{o(n)}`, dominated.

Total nondeterministic time `2^{O(εn)}`. Pick `ε` with the implied `O(εn) < γ n` (i.e.
`ε < γ/C_amp` for the absolute constant `C_amp` of the chain `6·(rate constant)·a`), and fix
`γ` with that `ε`. Then every branch halts in `< 2^{γn}`, and by §3 the machine decides `L*`. Hence
`L* ∈ NTIME[2^{γn}]`, contradicting Žák. So for every `N` there is `ℓ ≥ N` with no `s(ℓ)`-two-qubit-gate
Clifford+T circuit for `L_0 ∩ {0,1}^ℓ`. Together with `L_0 ∈ E^NP`, this is the exact-case theorem. ∎

(One may equally use `amplitude_TM_rate` without the side condition:
`(L+2)^{C(G+2)^{1/15}} = 2^{O(ℓ^{0.8}·(εℓ)^{1/15})} = 2^{O(ℓ^{0.8 + 1/15})} = 2^{O(ℓ^{0.867})} =
2^{o(εn)}`, so the time is still `2^{O(εn)}`. The side-condition form is cleaner.)

---------------------------------------------------------------------------------------------------

## 5. From "analysis algorithm" to lower bound (Obligation 4)

The invoked theorem is Williams' route [Wil13, Lemma 3.2 + Thm 6.1] via JMV `imp:jmv` and Žák
`imp:hier`, exactly as in `circuit-note/main.tex` §3 — the **classical** row-C argument. The only
change is the verifier of step (4): where row C builds a Tseitin `3`-CNF `ψ` and asks a `#3`-SAT/SAT
machine whether `∃j: D(j)=1`, we instead compute the single exact amplitude `Σ_j p_D(j)` and test
`= 0`. The exact-amplitude machine thus replaces *both* Tseitin and the SAT call. (It is still the
same Anthropic engine underneath: `amplitude_TM` is built on Anthropic's networks, `(H_A)`.)

Why the class arithmetic is unchanged:
- The guessed object is a *quantum witness circuit*, but it is guessed as a **classical string**, of
  length `2^{o(n)}`, which an `NTIME[2^{γn}]` machine can write down.
- Verification is a **deterministic classical** computation (`amplitude_TM_rate'`), `2^{o(n)}`-space
  input, `2^{O(εn)}` time. No quantum machine, no new class.
- `L_0 ∈ E^NP` is the identical classical membership (Lemma 3.2); the `NP` oracle fixes the lex-first
  witness, the final check is a decision. The lower bound is for `E^NP`, **not** `NEXP`/`NQP`: below
  `E^NP` one needs an easy-witness lemma for *linear*-size circuits (JMV's open problem), and the
  quantum move does not supply one (see `circuit-note` §Limits; unchanged).

So the quantum version of the algorithmic method goes through verbatim, with a guessed quantum witness
and a classical amplitude-based verifier.

---------------------------------------------------------------------------------------------------

## 6. The small-error case and why bounded error is out of reach (Obligation 5)

Now `W` computes `L_0` with error `≤ η_0 := 2^{-δℓ}`. The one-sided `a(i)=[p_W(i)=1]` breaks for
completeness (the correct `W` has `p_W ∈ [0,η_0]∪[1-η_0,1]`, not `{0,1}`), so amplify with `k`
copies.

**The quantity.** `Q := Σ_j p_D(j)^k`. Build it as one exact amplitude: one `|j⟩` register fanned out
to `k` independent `3`-copy detectors (sharing `j`), AND their `k` "clause `j` violated" bits, apply
the reflection `D_k†·CNOT·D_k`, and EPR-sum over `j`. For a fixed basis `j` the `k` blocks are
independent, so `Pr[all k report violated] = p_D(j)^k`, and the amplitude is `2^{-u}Σ_j p_D(j)^k`.
Two-qubit gate count:
```
G = 6·k·s(ℓ) + O(k n) = Θ( (k) · ε ℓ √log ℓ ).
```
**Test: accept iff `Q < 8^{-k}`.** (`Q = 2^u·amplitude`, computed exactly; `8^{-k}` is an exact
rational; comparison is decidable on the output integers.)

**Soundness (`x ∉ L*`, any `W`).** Round at `1/2`: `a(i) := [p_W(i) ≥ 1/2]`. `φ_x` unsat ⟹ `a` fails
some clause `j_0`, all three literals false under `a`. Positive-false: `a(y_t)=0`, `p_W(y_t)<1/2`,
`Pr[false]=1-p_W>1/2`. Negative-false: `a(y_t)=1`, `p_W(y_t)≥1/2`, `Pr[false]=p_W≥1/2`. So every
factor `≥ 1/2`, `p_D(j_0) ≥ (1/2)^3 = 1/8`, hence `Q ≥ p_D(j_0)^k ≥ 8^{-k}`: **reject**. (Holds for
arbitrary `W`.)

**Completeness (`x ∈ L*`, correct `W`, error `≤ η_0`).** `p_W(i)` is within `η_0` of `w*(x)_i`. Every
clause `j` is satisfied by `w*`; its true literal has `Pr[false] ≤ η_0`, so `p_D(j) ≤ η_0` and
```
Q = Σ_j p_D(j)^k ≤ 2^u · η_0^k = 2^{n + O(log n)} · 2^{-δ ℓ k}.
```
Want `Q < 8^{-k} = 2^{-3k}`, i.e. `k(δℓ - 3) > n + O(log n)`. Since `ℓ ≥ n`, for `n ≥ 6/δ` we have
`δℓ - 3 ≥ δn/2`, so `k·δn/2 > n + O(log n)` holds once `k ≥ ⌈3/δ⌉` (large `n`). So
```
k = O(1/δ)   copies suffice.   (matches the sketch)
```
**accept**. Thus `∃ accepting branch ⟺ x ∈ L*`.

**Time.** `(G+2)/√log(G+2) = Θ(kεℓ)` (same `√log` cancellation), so the amplitude step is
`2^{O(kεℓ)} = 2^{O(εn/δ)}`; the side condition holds a fortiori (`G` only grew). For `< 2^{γn}` take
`ε < γδ/C_amp`, i.e. **`ε = Θ(δ)`** — "for every `δ` there is `ε > 0`". Contradiction as before.

**Why NOT bounded (constant) error — state this prominently.** With constant error `η_0 = 1/3`,
completeness gives only `p_D(j) ≤ 1/3` (a single `W`-evaluation on the true literal errs with
probability up to `1/3`; the other two factors are `≤ 1`), so `Q ≤ 2^n·3^{-k}`, while soundness still
gives `Q ≥ 8^{-k}`. Separating needs `2^n·3^{-k} < 8^{-k}`, i.e. `2^n < (3/8)^k < 1` — impossible for
any `k ≥ 1`. To force a gap one needs `(8/3)^k > 2^n`, i.e. `k = Θ(n)` copies. But then
`G = Θ(n·εℓ√log ℓ) = Θ(εℓ²√log ℓ)` and
`(G+2)/√log(G+2) = Θ(εℓ²)`, so the amplitude step is `2^{Θ(εℓ²)} ≫ 2^{γn}`: **the budget is
destroyed.** Equivalently, standard majority-vote amplification of `W` from error `1/3` to `2^{-δℓ}`
multiplies the two-qubit-gate count `s` by `Θ(ℓ)`, the identical `~ℓ` blowup. So the method
intrinsically caps at error `2^{-δℓ}` (with the `δ` tied to `ε`) and cannot reach bounded error. The
exact case (error `0`, `k = 1`, threshold `0`) is the strongest and cleanest endpoint, strictly
separated from the small-error regime.

---------------------------------------------------------------------------------------------------

## 7. Novelty (literature checked; public terms only)

**New, as far as the search found.** No prior work uses Williams' algorithmic method (or a `#SAT`/
amplitude algorithm) to prove a lower bound on the **two-qubit-gate count of quantum circuits**
computing an explicit `E^NP` language. The result is a byproduct of the 2026 ETH refutations and of
this repo's exact-amplitude theorem, and is the quantum analogue of row C at the same `ℓ√log ℓ` rate.

What exists and how it differs:

- **Chia, Chou, Jiayu Zhang, Ruizhe Zhang, "Quantum Meets the Minimum Circuit Size Problem,"
  ITCS 2022 (arXiv:2108.03171).** Their fine-grained hardness of MQCSP needs an *unconditional*
  quantum circuit lower bound for a specific *partial* function, obtained by showing a small quantum
  circuit for it would be a quantum read-once formula and then *dequantizing* to a classical read-once
  formula — a special-model technique, not the algorithmic method, not for `E^NP`, and resting on
  *Quantum ETH* (an assumption the refutations, if correct, bear against). Different object, different
  method, opposite dependence on ETH.
- **Follow-up: Chia, Hasegawa, Le Gall, Shen, "Fine-Grained Complexity for Quantum Problems from
  Size-Preserving Circuit-to-Hamiltonian Constructions," 2026** — local-Hamiltonian / quantum
  partition-function fine-grained bounds, not quantum circuit-size lower bounds.
- **"Improved Circuit Lower Bounds and Quantum-Classical Separations," arXiv:2408.16406** — proves
  `E^NP ⊄ GCC^0` (classical circuits, extends Williams JACM'14) and quantum-*classical separations*
  (`QNC^0` vs `GC^0`, `BQLOGTIME ⊄ GC^0`, a `BQP`-oracle separation). These are class containments /
  separations, **not** gate-count lower bounds against quantum circuits for an explicit language.
- **Strong-simulation lower bounds: Huang-Newman-Szegedy (arXiv:1804.10368), "QSETH strikes again"
  (arXiv:2309.16431), and relatives.** These assume SETH/QSETH to lower-bound the *time* of a
  classical strong simulator of a quantum circuit. They run the *opposite* direction (assume hardness
  ⟹ bound simulation time); here we use a fast algorithm (the refutation) to bound circuit *size*,
  and we bound the size of the *quantum* circuits themselves, not of a classical simulator.
- Neither OpenAI's nor Anthropic's manuscript mentions quantum circuits at all (confirmed in
  `research/quantum-circuits.md` §1, and consistent with `circuit-note` §Related work).

**Verdict: this specific statement (algorithmic-method / Williams-style lower bound against the
two-qubit-gate count of Clifford+T circuits for `E^NP`, via the exact-amplitude engine, at rate
`ℓ√log ℓ`) appears to be new.** It is best positioned as the quantum-circuit companion of row C,
with the explicit non-claim that it separates BQP/BQE from anything classical.

---------------------------------------------------------------------------------------------------

## 8. What a Lean formalisation would need (do NOT do now)

Reusable as-is: `Gate n`, `amplitude`, `twoCount`, `hcount`, `circCode`, and `amplitude_TM_rate'`
(`QTheorem.lean`, `QRate.lean`); the path-sum core (`Quantum/Circuit.lean`, `Quantum/Paths.lean`); and
the row-C lower-bound scaffold (`Circuits/LowerBound.lean`, `Main.lean`, `Arith.lean`,
Anthropic's lazy-diagonalisation / `Tied.TopM`).

New pieces, roughly in order of effort:
1. **Reversible encoder.** A `Gate`-circuit realization `Ê_x` of the classical JMV/`StForm` encoder
   `E_x` (Toffoli/CNOT), with a proof that on basis `|j⟩` it outputs `|E_x(j)⟩`. Likely the hardest
   bridge (classical succinct encoder ⟶ quantum reversible circuit).
2. **Reflection identity.** `⟨j,0,1| D†·CNOT·D |j,0,0⟩ = Pr[detector=1]`, inside the `Paths.lean`
   path-sum formalism; and the product formula `p_D(j) = ∏_t Pr[literal t false]` from disjoint
   registers (tensor factorization on product basis inputs).
3. **EPR-sum identity.** `Σ_j ⟨j|M|j⟩ = 2^u ⟨Φ| M⊗I |Φ⟩`, `|Φ⟩` prepared by `u` EPR pairs, as a
   `Gate`-circuit with `twoCount = u`.
4. **Soundness lemma.** `Σ_j p_D(j) = 0 ⟺ a := [p_W=·] satisfies φ_x`, linking to Anthropic's
   `StForm`/`Sat`. Small-error variant: the threshold lemma (`soundness ⟹ Q ≥ 8^{-k}`;
   `completeness ⟹ Q ≤ 2^u η_0^k`; `k = ⌈3/δ⌉`), and exact comparison of `Q` with `8^{-k}` in
   `Z[ω]/√2^·`.
5. **Arithmetic module** (analogue of `Circuits/Arith.lean` + `QRate`'s `rate_pol`/`gpart_le`):
   `G = 6ks + O(kn)`, side condition `ℓ^{0.8} ≤ (G)^{0.9}` for large `ℓ`, and the exponent
   `(G)/√log G = O(kεℓ)` (the `√log` cancellation) — the delicate real-analysis step.
6. **Assembly / diagonalisation.** Thread the two-qubit-gate size function through the row-C
   infinitely-often scaffold with the quantum verifier in place of `#3`-SAT; produce
   `∃ ε>0, L_0∈E^NP ∧ ∀N ∃ℓ≥N, ¬(quantum-DecidedAt ...)` for the exact and small-error forms.
7. **Definitions to add:** the predicate "Clifford+T circuit computes `L_0` at length `ℓ` with error
   `η` and description `≤ 2^{ℓ^{0.8}}`"; hardwiring basis inputs; and the exact zero/threshold tests
   as decidable predicates on the output integers.

Expected axioms: the three standard ones (`propext`, `Classical.choice`, `Quot.sound`), as for row C
and the amplitude theorems.

---------------------------------------------------------------------------------------------------

## 9. Pointers

- `circuit-note/main.tex` §2–3 (row C, Žák, JMV, Lemma 3.2, `L_0`, constant bookkeeping).
- `quantum-note/main.tex` thm:main, §3 (path-sum, Galois `lem:galois`, Kronecker `lem:kron`, the
  `0.9` side condition, the `δ`/rate forms).
- `lean-bridge-anthropic/bridge/EthFollowup/Quantum/QTheorem.lean` (`amplitude_TM`),
  `.../QRate.lean` (`amplitude_TM_rate`, `amplitude_TM_rate'`, side condition `log(L+2)≤(G+2)^{9/10}`,
  rate exponent `C·G/√log(G+2)`).
- `research/quantum-circuits.md` (novelty search of the two manuscripts; exact-amplitude corollary),
  `research/circuit-lower-bounds.md` §3 (why the classical route stops at `E^NP`/`n√log n`).
