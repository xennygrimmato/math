# An almost-everywhere version of the E^NP ⊄ SIZE(ε n √log n) bound

Status: **on paper; reviewed by a second (opus) agent on 16 Dec 2026 (report: `circuit-ae-review.md`, verdict
"sound with fixes"); not reviewed by a human; nothing machine-checked.** The i.o. theorem it strengthens is
`circuit-note/main.tex` Theorem 1.1 (first part Lean-checked).

**Prior work (found by the referee, verified by us from the source): this theorem is not new.** Charlie Cruz,
*Almost-everywhere circuit lower bounds for E^NP from sparse 3-SAT algorithms*, research note 02, dated 23 November
2026, revised 25 November 2026, github.com/SeniorMars/ai-research (folder `02-almost-everywhere-circuit-lower-bounds`,
AI-generated per the repository README), proves: if width-3 CNFs on V declared variables with ≤ 5V clauses are decided
in time O(V^b 2^{AV/a(V)}) for a nondecreasing unbounded rate a, then some W ∈ E^NP has size(W_n) > c·min{n a(n), 2^{ρn}}
at every sufficiently large n (his Theorem 1); the abstract states the n√log n case, and §5 there instantiates it
with OpenAI's and Anthropic's engines. His method is the one below: the Chen–Lyu–Williams bounded-witness refuter, a
verifier that reads the occupied part of the initial tape directly (his Lemma 1), so that the SAT query grows
linearly in the gate budget. He also gets the general-rate form and, from exact counting, a basis with unbounded AND
and OR. Tomar (arXiv 2612.00720, Cor. 5.38) already cites it. What this file adds is only an independent
re-derivation through the published refuter theorem (Chen's thesis Thm 6.3.3) with the explicit constant 36aCε < 1
tied to our i.o. note. It should be read as a verification of Cruz's Theorem 1 at the rate √log, not as a result.

## 1. Statement

Hypothesis (H_A) as in circuit-note: a deterministic multitape machine decides satisfiability of a 3-CNF with
M clauses (no repeated clause, encoding length L) in time L^C · 2^{3C M/√log M}. (Anthropic's engine; Lean-checked
there as a rate statement, see circuit-note §1.)

**Theorem A (a.e.; Cruz 2026, Thm 1, at rate √log).** Assume (H_A). There are a language L ∈ E^NP and a constant
ε > 0 such that for every ε' < ε and every sufficiently large m, L ∩ {0,1}^m has no circuit over B₂ (fan-in-two
gates, arbitrary gate functions, unbounded fan-out) with at most ε' m √log m gates. In the notation of Chen–Hirahara–Ren / Li:
E^NP ⊄ i.o.-SIZE[ε m √log m].

The constant: ε < 1/(36 a C) where a is the constant with v ≤ a·t + O(log n) for the tableau of A_FS^T (a = 2 for
the plain T×T tableau of a multitape machine, times the exponent of any polynomial simulation overhead in A_FS^T;
JMV's local reduction is NOT available here, since it needs T ≥ 2^{Ω(n)}) — the same arithmetic as the i.o.
theorem (circuit-note Lemma 3.4), up to the length slack of §4 (which costs the factor 1 − o(1), hence ε' < ε).

With OpenAI's engine (H_O) the same proof gives ε m √log m/(log log m)² a.e.

## 2. What is imported

(I1) **Fortnow–Santhanam a.e. hierarchy with sublinear witnesses** [FS16 Thm 4.1 (original, tree-shaped
diagonalisation, multitape model: NTIMEGUESS(t₂,2g) ⊄ i.o.NTIMEGUESS(t₁,g) for n ≤ t₁ = o(t₂), g = o(n)); the
chain-shaped variant we use is CLW20 Thm I.12 = Chen's thesis Thm 1.5.8, proved in thesis §6.2]. NTIMEGUESS[t(n), g(n)] = languages decided by nondeterministic machines running in O(t(n))
steps and guessing at most g(n) bits. For every time-constructible T with n ≤ T(n) ≤ 2^{poly(n)},
NTIME[T(n)] ⊄ i.o.-NTIMEGUESS[o(T(n)), n/10].
Proof idea (Chen thesis §6.2): the language L_FS^T accepts ⟨M, n, z⟩ (|z| = n/10) iff V_M(⟨M,n,0^{n/10}⟩, T, z) = 0
and M accepts ⟨M, n, z+1⟩ within T steps with ≤ n/10 guesses. A chain argument over the 2^{n/10} strings z
shows every NTIMEGUESS[o(T), n/10] machine M disagrees with L_FS^T at *every* large length n.

(I2) **Refuter** [CLW20 Thm I.13; Chen thesis Thm 6.3.3]. There is a deterministic algorithm R^T such that for
every fixed M satisfying the promise of (I1) and all large n, R^T(M, 1^n) outputs x ∈ {0,1}^n with
L_FS^T(x) ≠ M(x), in poly(T(n)) time with adaptive access to a SAT oracle. (Binary search along the chain;
each query "M(x_i) = ?" and "V_M(x_1,T,w_i) = ?" is a SAT query of size poly(T).)

(I3) **Succinct tableau** (Williams Thm 6.1 sketch; Arora–Barak succinct 3SAT; Anthropic's `StForm` is a Lean
instance; Cruz Lemma 1 is the same device). For L_FS^T ∈ NTIME[T(n)], T = 2^{t(n)}: for each x ∈ {0,1}^n there
is a 3-CNF φ_x with 2^u clauses on variables {0,1}^v, u, v ≤ a·t(n) + O(log n), such that x ∈ L_FS^T iff φ_x is
satisfiable, and such that
 (a) the clause map j ↦ (three variable indices, three signs) is computed by a circuit E on u inputs with
     c₁·u gates **for all clauses outside the input block**, and E does not depend on x;
 (b) the input block is the set of O(1) unit clauses per i < n that fix the symbol-component bits of cell (0,i)
     to encode x_i; its clause indices form an interval computable from n.
 This is the standard Cook–Levin tableau of a multitape NTM: x enters only through the occupied part of row 0.
 Blank cells (0,i) for i ≥ n (guarded by a comparator with n), the initial state and head bits, the other
 tapes' blank rows, the transition windows (where the nondeterminism lives) and the accept clauses are all
 x-independent. With the plain T × T tableau, a = 2 up to the simulation-overhead exponent.

(I4) The Anthropic engine (H_A), exactly as in circuit-note.

## 3. The weak machine W

Fix ε with 36 a C ε < 1 and put s(v) := ⌊ε v √log v⌋. Put b := 50 ε a (a is fixed before T, so there is no circularity) and
  t(n) := ⌊ n / (b · log^{3/2} n) ⌋,   T(n) := 2^{t(n)}.
T is time-constructible and n ≤ T(n) ≤ 2^{poly(n)} for large n. Let L := L_FS^T, φ_x, u, v = v(n) as in (I3).

W on input x ∈ {0,1}^n:
 1. Read the first ≤ n/10 guess bits as the description of a circuit K on v inputs with exactly s(v) gates
    (dummy gates allowed; a header with the output index; each gate: two predecessor indices of ⌈log(v+s)⌉ bits
    and 4 bits of gate type). Reject if malformed, or if a reference is forward or out of range.
 2. Input block, deterministically: for each i < n and each component variable of cell (0,i), evaluate K there
    and reject unless the values encode x_i. Time O(n · s · polylog) = 2^{o(t)}.
 3. Check circuit D on u inputs: D(j) := [j is a valid non-input clause index] ∧ [clause j is violated by the
    assignment i ↦ K(i)]. By (I3)(a) this is E (c₁u gates), three copies of K (3s gates), three XORs with the signs,
    two ANDs, and a comparator on j (O(u) gates). Size S ≤ 3 s(v) + c₂ u. **D does not depend on x** (only
    on n and K).
 4. Tseitin: 3-CNF ψ with M ≤ 4S + 1 clauses after deleting tautological and repeated clauses, satisfiable iff
    some non-input clause is violated.
 5. If M ≤ 1 or fewer than 4 variables occur, decide ψ by brute force; otherwise run the engine of (H_A) on ψ.
    Accept iff ψ is unsatisfiable.

**Guess bound.** |K| ≤ s(v)(2⌈log(v+s)⌉ + 4) + O(log v) ≤ 2.1 ε v log^{3/2} v for large v. Since v ≤ a t(n) + O(log n)
≤ a n/(b log^{3/2} n) + O(log n) and log v ≤ log n, |K| ≤ 2.1 ε a n/b + o(n) = 0.042 n + o(n) < n/10.

**Time bound.** Steps 1–4 and the encoding take poly(n, s) = 2^{o(t)}. Step 5 takes
L^C 2^{3CM/√log M} with M ≤ 12 s(v) + 4c₂u + 1 ≤ 12 ε v √log v + O(v), and v ≤ a t + O(log n), so the exponent is
≤ 36 a C ε t (1 + o(1)) + O(t/√log t) = (36 a C ε + o(1)) t. As 36aCε < 1, W runs in 2^{(1−δ)t} = o(T(n)) steps
for a constant δ > 0. (Model: W's steps are counted by V_W itself, so no simulation overhead enters W's time.
The overhead of A_FS^T simulating the W-th machine for T steps enters A_FS^T's running time T·poly(n) (or its
RAM→TM conversion), hence v and the constant a, which is fixed independently of ε and T.)

So W ∈ NTIMEGUESS[o(T(n)), n/10] and satisfies the promise of (I1), (I2) at every large n.

**Soundness.** If W accepts x then for the guessed K every clause of φ_x holds under i ↦ K(i): the input-block
clauses by step 2, the others because ψ is unsatisfiable. So φ_x is satisfiable and x ∈ L.

## 4. The hard language

By (I1), W ≠ L at every large n; by soundness the disagreement is L(x) = 1, W(x) = 0. At such x: φ_x is
satisfiable, yet **no circuit of size ≤ s(v) on v inputs has a truth table that satisfies φ_x** (otherwise the
branch guessing it would accept). In particular the lexicographically first satisfying assignment
w*(x) ∈ {0,1}^{2^v}, viewed as O_x : {0,1}^v → {0,1}, has circuit complexity > s(v).

By (I2), z_n := R^T(W, 1^n) is such an x, computable in poly(T(n)) = 2^{O(t(n))} time with a SAT oracle.

Lengths. Pad the variable set so that v(n) := a·t(n) + ⌈c log n⌉ + c' exactly; then v is nondecreasing and
v(n+1) − v(n) ≤ c₃ := a + 1 (t increases by at most 1 per step, the ceiling by at most 1).
For m large let n(m) := max{n : v(n) ≤ m}, so v(n(m)) ∈ [m − c₃, m].

Define L_hard at length m: on input y ∈ {0,1}^m, compute n = n(m), z = z_n, then fix the bits of w*(z) one at a
time with the NP oracle ("does φ_z have a satisfying assignment extending the prefix p?", 2^v queries of
length 2^{O(v)}), and output O_z(y_{≤ v(n)}).

E^NP membership: n(m) = Θ(m log^{3/2} m); writing out φ_z (2^u clauses) costs 2^{O(m)}; R^T runs in
2^{O(t(n))} ≤ 2^{O(m)}; the bit-fixing takes 2^{v} NP queries of length 2^{O(m)}. Output 0 if φ_z is unsatisfiable or
n(m) is below the threshold of (I2). So L_hard ∈ DTIME[2^{O(m)}]^NP = E^NP.

Hardness at every large m: a circuit for (L_hard)_m with g gates yields, by fixing the last m − v inputs to 0,
a circuit for O_{z_n} with ≤ g gates, so g > s(v(n)) ≥ s(m − c₃) ≥ s(m) − c₃ ε √log m − 1. Hence
(L_hard)_m ∉ SIZE[(1 − o(1)) ε m √log m], and in particular ∉ SIZE[(ε/2) m √log m] for all large m. ∎

## 5. Remarks

* **No PCP, no approximation.** CLW need PCPs of proximity for CAPP/Gap-UNSAT and average case; with an exact
  SAT engine the worst-case a.e. argument is Williams' witness-circuit guess plus (I1)+(I2). The only new
  constraint is the n/10 guess bound, satisfied by taking the hierarchy length n ≈ 50εa · v log^{3/2} v, i.e.
  polylogarithmically larger than the hard function's length v. This is also why the trick in step 2 matters:
  encoding x inside the check circuit would cost Θ(n/log n) gates (information-theoretically necessary, since
  2^{n/10} inputs must be told apart), i.e. Θ(v √log v) extra gates — the same order as 3s(v); it would only
  change ε. Checking the input block directly removes it entirely.
* **Same ε.** The lower-bound constant is governed by 36aCε < 1 exactly as in the i.o. theorem; a.e. costs
  only the slack s(m − c₃). The guess bound fixes b = 50εa, i.e. the hierarchy length, not ε.
* **Not average case.** CLW's average-case extension (XOR lemma + PCPP) has polynomial overheads and does not
  apply at size n√log n.
* **Not NE / NEXP.** Still needs an easy-witness lemma at linear size (JMV's open problem).
* **The constant is not explicit** (C is existential), as before.
* **Relation to range avoidance.** Li (STOC'24): S₂E ⊄ i.o.-SIZE[2^n/n], and ZPE^NP, Σ₂E∩Π₂E likewise.
  E^NP ⊆ S₂E, so Theorem A is weaker in size but for a smaller class.
* **Priority.** Cruz (23 Nov 2026) proved Theorem A first, in greater generality (see the status paragraph).
  OpenAI Cor 1.4, Wu–Wang and CGGM TR26-313 state only the i.o. form; CGGM do not cite Cruz.
* **Lean.** Anthropic's module proves the linear i.o. version by lazy diagonalisation. An a.e. formalisation
  would need (I1)+(I2): the chain lemma and binary search are elementary; the cost is a universal simulation
  V_M inside the succinct formula. Not attempted.

## 6. Checks (items 2–5 done by the referee; 1 remains)
1. Re-read FS16 (CCC'16) itself for the exact hierarchy statement and the machine model.
2. Confirm CLW Thm 6.3.3's promise is exactly "o(T) time and ≤ n/10 guesses" and that R needs only the index of M.
3. Verify step 2's input-block trick against the concrete tableau encoding (initial configuration also
   includes blank cells and the guess tape; those clauses are x-independent and go to D).
4. Verify the per-step increase bound c₃ on v(n) for the chosen explicit encoding.
5. Adversarial pass by a second agent.
