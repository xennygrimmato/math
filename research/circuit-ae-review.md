# Referee report on `research/circuit-ae.md` (a.e. E^NP ⊄ SIZE[ε m √log m])

**Verdict: SOUND WITH FIXES for the mathematics. The novelty claim (§5, line 126–127) is FALSE.** The theorem, with the
same method and the same "read the initial row directly" trick, is in Charlie Cruz, *Almost-everywhere circuit lower
bounds for E^NP from sparse 3-SAT algorithms*, research note 02, 23 Nov 2026, revised 25 Nov 2026
(github.com/SeniorMars/ai-research, `02-almost-everywhere-circuit-lower-bounds/`). Tomar, arXiv 2612.00720 (v5),
Cor. 5.38 and ref. [41], already cites and uses it. See item 7.

Sources read: the draft (138 lines); Chen's thesis text (`chen-thesis.txt`), Thm 1.5.8/1.5.9 at lines ~1069–1100,
§4.5 at 2827–2990 and Ch. 6 at 4281–4700; `circuit-note/main.tex` §§1.2, 2, 3 and 7; Cruz note 02 (`.tex`, 563 lines,
read in full through §5). I did not fetch FS16 itself; I relied on Chen's restatement and proof.

---

## 1. Promise of the refuter for W — CORRECT (one constant needs restating)

* **The promise holds unconditionally given (H_A).** The promise of Chen Thm 6.3.3 is that the M-th machine "runs
  in o(T(n)) time and guesses no more than n/10 bits of witness" (thesis, the statement just before "Proof. Let (M,1^n)
  be an input to R^T"). It uses Lemma 6.2.2 only through "A_FS^T can simulate M faithfully" on the chain inputs, i.e.,
  V_M(·, T(n), ·) ≠ ⊥ there. W is one fixed machine once the engine is fixed. Its time and guess bounds hold on every
  branch of every input and need no circuit assumption. This is the right structure: in Chen §4.5 (proof of
  Thm 1.5.1, lines ~2905–2915), A_PCP likewise satisfies the promise unconditionally, and soundness alone fixes the
  direction of the disagreement.
* **Guess bound.** I checked it. |K| ≤ s(2⌈log(v+s)⌉+4) + O(log v), with log(v+s) = log v + ½ log log v + O(1). So
  |K| ≤ (2+o(1)) ε v log^{3/2} v. With v ≤ a t + O(log n), t = ⌊n/(b log^{3/2} n)⌋ and log v ≤ log n, this gives
  |K| ≤ (2+o(1)) ε a n/b + o(n) = 0.04 n + o(n) < ⌊n/10⌋. Correct. The header (gate count, output index) is O(log n)
  bits. Add it explicitly.
* **Time bound.** M ≤ 4S+1 ≤ 12 s(v) + 4c₂u + 1. Since M ≥ v for large v, log M ≥ log v, and x/√log x is increasing.
  So 3CM/√log M ≤ 36Cεv + O(u/√log u) ≤ (36aCε + o(1)) t. L = poly(s,u) = 2^{O(log t)}. Correct, and it is the same
  computation as circuit-note eq. (exp).
* **The model remark (lines 76–79) misplaces the overhead.** V_M counts M's own steps. The universal-simulation
  overhead therefore does not enter W's running time. It enters the running time of A_FS^T, and through it v:
  A_FS^T simulates the M-th machine for T(n) steps with M ≤ n (unary in ⟨M,n,z⟩), so it runs in T·poly(n), or worse
  in a RAM→TM conversion. The slack T^δ in W does not "absorb" this. What is needed is that a, defined as
  v ≤ a·t + O(log n) for the tableau of A_FS^T, is a constant fixed independently of ε and T. It is: for a multitape
  enumeration and the plain tableau, A_FS^T runs in time T' = T·poly(n), and v = 2 log T' + O(1) = 2t + O(log n).
  Chen fixes RAMs (Ch. 6, §6.1: "we assume all machines are random-access machines", and "the specific model does not
  really matter"). Either use a multitape enumeration throughout, as FS16 and Cruz do, or put the RAM→TM overhead
  exponent into a. There is no circularity: b = 50εa needs a to be known before T is chosen, and a does not depend
  on T.

## 2. Soundness and the input-block trick — CORRECT for the plain tableau; GAP as written for "JMV"

* **Plain Cook–Levin tableau of a multitape NTM.** The input x enters only through row 0. The x-dependent clauses are
  the unit clauses fixing the symbol-encoding bits of cells (0,i), i < n. A symbol uses O(1) bits, so there are
  O(1) clauses per i, not one as on line 61. Everything else is x-independent: the blank cells (0,i) for i ≥ n,
  guarded by a comparator with n; the initial state and head bits at cell (0,0); the other tapes' blank row 0; the
  window/transition clauses; and the accept clauses. Nondeterminism lives in the transition windows (or in choice
  bits, as in Cruz Lemma 1), so there is no x-dependent guess tape. The clause map for these clauses is linear: it
  takes increment, decrement and compare on row and column indices, plus a constant table. So |E| = O(u) is right
  for this encoding, and soundness (line 83–84) is right once the partition "input block ∪ rest" is exact. W must
  check all O(1) component bits of each cell (0,i), i < n. This is exactly what Cruz Lemma 1 does ("evaluate the
  supplied circuit at all component addresses of cell j in row zero, and compare … including the head and the
  left-end convention").
* **ERROR: JMV, a = 1+o(1) (lines 17, 41, 48).** circuit-note §2 imports JMV for T ≥ 2^{Ω(n)}, where the decision
  trees have depth O(log r) with r = n/log T = O(1). Here log T = t = n/(b log^{3/2} n), so r = Θ(log^{3/2} n) and the
  local circuits are no longer O(1)-size per output bit. E_x also depends on x, and the input-block structure (I3)(b)
  is not stated by JMV. Drop JMV and state a = 2 times the model-overhead exponent. Only ε changes.
* (I3)(b), "variable index computable by O(u) gates", is irrelevant: step 2 is a deterministic loop that needs only
  poly(n) time.

## 3. The key inference in §4 — CORRECT

At the refuter output x, soundness forces L(x)=1 and W(x)=0. Take any circuit K with ≤ s(v) gates whose truth table
satisfies φ_x. Its branch passes step 1, since every such circuit has a well-formed padded encoding (this needs
dummy gates; say so). It passes step 2, since K satisfies the input-block clauses. In step 3, D ≡ 0 because K
satisfies the others. In step 5, ψ is unsatisfiable, the engine is a correct decider by (H_A), and the branch accepts.
That contradicts W(x)=0. The only other ways W can reject are malformed encodings and K-violations. There are no
time-outs: W has no clock, and the engine's bound is unconditional under (H_A). So every satisfying assignment of
φ_x, in particular w*(x), has circuit complexity > s(v). This is the same step as Cruz §4 ("a circuit for any such
table would supply an accepting description to M(x_j,·)").

Missing detail: (H_A) needs M ≥ 2 and at least 4 occurring variables (circuit-note, (H_A) at line ~136). Step 5 must
brute-force the degenerate ψ, as circuit-note step (4) does.

## 4. E^NP membership — CORRECT, with sloppy text

* n(m) = Θ(m log^{3/2} m), because n ≈ (b/a)·v log^{3/2} v. Delete the garbled "n(m) ≤ poly(m)·2^{O(m)}…" on line 103.
* R^T(W,1^n) runs in poly(T(n)) = 2^{O(t)} = 2^{O(m/a)} time. Its SAT queries ("W(x_i)=1?", and the Case-2 search for
  the least accepted witness of x_1, Chen Thm 6.3.3 proof) have length poly(T) = 2^{O(m)}. That is allowed in E^NP.
* φ_z has 2^u = 2^{O(m)} clauses. Writing it out by evaluating the (x-independent) clause map plus the input block
  costs 2^{O(m)}. Each "extendable prefix" query is an NP query of length 2^{O(m)}, and there are ≤ 2^v + 1 of them.
  For small n, or if φ_z is unsatisfiable, output 0, so L_hard is total. Total cost 2^{O(m)}: correct.

## 5. Length bookkeeping and the prefix trick — CORRECT after fixing the definition of v

* v must be an exact function of n, not an upper bound: pad the variable set so that v(n) := 2t(n) + ⌈c log n⌉ + c'
  exactly. t(n) is nondecreasing for large n, since x/log^{3/2}x is increasing once ln x > 3/2, and it grows by at
  most 1 per step. ⌈c log n⌉ grows by at most 1 per step for large n. Hence c₃ = 3 for a = 2. The phrase "by o(1)
  on average" (line 96) is not a proof; replace it.
* n(m) = max{n : v(n) ≤ m} gives v(n(m)) ∈ [m − c₃, m]: correct.
* Prefix trick: fixing m − v inputs to constants never adds B₂ gates. So a g-gate circuit for f_m gives a ≤ g-gate
  circuit for O_z: correct (as in Chen §4.5, step 3, line ~2985).
* Bound: g > s(m − c₃) = (1 − o(1)) ε m √log m: correct. **However, Theorem A as stated (line 13–14, "at most
  ε m √log m gates") does not match the proof.** Either state (1−o(1))ε, or state it for every ε' < ε (equivalently
  ε/2).

## 6. Use of FS16/CLW — CORRECT with two clarifications

* L_FS^T is paraphrased correctly (Def. 6.2.1, including the clause "only required for z ≠ 1^{n/10}"; draft line 30
  omits it). |z| = ⌊n/10⌋ (footnote 1).
* The encoding ⟨M,n,z⟩ = 1^M 0 1^{n−M−2−|z|} 0 z needs n ≥ M + 2 + |z|. With M = index(W) fixed and |z| = n/10, this
  holds for large n. Say so.
* R^T takes the index of W and 1^n only. The E^NP machine hardwires the index. Correct.
* CLW Thm I.13 / thesis Thm 6.3.3 is stated for one fixed T. Here T = 2^{t(n)} with t time-constructible, and
  n ≤ T ≤ 2^{poly(n)}: fine.
* The FS16 statement quoted at line 26, NTIMEGUESS(t₂,2g) ⊄ i.o.NTIMEGUESS(t₁,g), is not what is used. The draft uses
  Chen's chain version (n/10 guesses for both machines, the hard language in NTIME[T]). Cite Thm 1.5.8/6.3.3 only,
  or say explicitly that the chain form is Chen's adaptation (thesis line ~4351: "adapted from [FS17, FS16]").

## 7. Novelty — ERROR

* **Cruz note 02 (Nov 2026), Theorem 1.** Assume a deterministic algorithm decides width-≤3 SAT on V declared
  variables with ≤ 5V clauses in time O(V^b 2^{AV/a(V)}). Then there is W ∈ E^NP with C_{B₂}(W_n) > c·min{n a(n),
  2^{ρn}} *for every sufficiently large n*. The abstract states the n√log n instance explicitly: "requires
  Ω(n√log n) fan-in-two gates over the full binary basis at every sufficiently large input length n". The proof is the
  draft's proof. It uses an interpreter running the "root-and-successor" chain of CLW (§2.1), tables on {0,1}^n read
  as tableau rows (§2.2), and Lemma 1: "We first check the occupied cells of row zero directly", the rest goes into a
  Tseitin CNF with 4G+1 clauses, and one SAT call. It also has a chain binary search (§4) and lexicographically
  first table selection with ≤ 2^n+1 SAT queries.
* **(H_A) implies Cruz's hypothesis** with a(V) = √log V. Remove repeated clauses. Then M ≤ 5V gives exponent
  3C·M/√log M ≤ 15C·V/√log V, L = poly(V), and the degenerate cases are brute-forced. So Theorem A is an immediate
  corollary of Cruz Thm 1. The (H_O) remark (line 21) is likewise Cruz's line ~507:
  "Ω(n√log n/(log log n)²) at every sufficiently large length".
* **Cruz already makes the draft's §5 point about encoding x.** Cruz §3, "The square-root logarithm case": a Lupanov
  lookup of O(m/log m) = O(s+n) gates can even check the whole initial row inside the SAT query. This matches the
  draft's §5 observation that hardwiring x would "only change ε". The draft's claim that hardwiring is
  "information-theoretically" Θ(n/log n) is fine, and it agrees with Cruz.
* **Tomar, arXiv 2612.00720 v5,** Cor. 5.38(ii) and the proof on p. 64, applies "the inverse sparse-SAT rate theorem
  of Cruz [41, Section 5]" to get W ∈ E^NP needing c n^{1/(1−δ)} gates "at every sufficiently large length". So the
  a.e. transfer is already cited in the 2026 literature.
* **Other comparisons.** OpenAI Cor 1.4, Wu–Wang 2611.02560 and circuit-note Thm 1.1 are i.o., which is consistent
  with the draft. I did not re-open CGGM TR26-313. CHR24/Li24 (S₂E, Σ₂E, ZPE^NP ⊄ i.o.-SIZE[2^n/n]) are
  unconditional, for classes containing E^NP. Li–Yang 3.1n and Mishra–Santhanam are unconditional linear bounds.
  The draft's comparison text is otherwise fine, but it should say that Theorem A is *conditional* while those are
  not.
* **Web searches** ("almost-everywhere … E^NP … n sqrt log n 2026") also turned up preprints.org 202611.0576, which I
  could not read (blocked), and Nag's ECCC TR26-167 (a.e. bounds for SYM∘THR/THR∘THR, not B₂ superlinear). Neither
  changes the conclusion.
* **What the draft can still claim:**
  1. An explicit constant 36aCε < 1 tied to the clause-branch engine constant of (H_A). Cruz's constants are
     A, K, η with AKη + Bρ < 1/80, and are less explicit.
  2. A route through the published Chen/CLW refuter, rather than Cruz's self-contained interpreter.
  3. The hard function's length v is polylogarithmically smaller than the hierarchy length n. In Cruz the hard
     length is the address length n and the chain-input length is m = O(s log n + n), so this is the same thing in
     different notation.
  None of these is a new theorem.

## 8. Other holes

* **Tseitin/(H_A) fit — GAP, minor.** Gates whose two predecessors coincide, and constant-like gate types, produce
  width-<3 or repeated clauses. Delete tautologies and duplicates, as circuit-note step (3) does. Then M ≤ 4S+1 still
  holds, and add the brute-force fallback (item 3).
* **What W must compute — fine.** It needs v(n), s(v), t(n), the interval of the input block, the cell→variable map
  and the gate description of E, all in poly(n) time. T(n) = 2^{t(n)} is never written down by W. Say this.
* **B₂ gate-type encoding** uses 4 bits per gate: fine. "Malformed" must include forward references and out-of-range
  indices (Cruz §3.1).
* **D's input range.** If the number of clauses is not a power of two, clause indices j ≥ #clauses must map to a
  tautology (or D must AND with a comparator). Add O(u) gates.
* **Step 2 time** is n·poly(s) = 2^{O(log n)}: fine. The statement "2^{o(t)}" is true but understated.
* **Status line (line 3)** should record that Cruz's note was found during review.

---

## Concrete edits

1. Lines 12–15: state the bound as (1−o(1))ε m√log m, or "for every ε' < ε". Add "conditional on (H_A)".
2. Lines 17–18, 41, 48: delete the JMV / a = 1+o(1) option. Set a := 2·(exponent of A_FS^T's running time in T, up to
   poly(n) factors). For a multitape enumeration and the plain tableau, a = 2. State that a is fixed before b = 50εa
   and T are chosen.
3. Line 26: replace the quoted FS16 form with Chen Thm 1.5.8 / Def. 6.2.1 (thesis ~1069–1100, 4351–4370), noting
   the chain construction is Chen's adaptation. Add the "z ≠ 1^{n/10}" clause on line 30 and the side condition
   n ≥ index(W) + 2 + ⌊n/10⌋.
4. (I3), lines 39–48: define the input block as the O(1) unit clauses per i < n fixing the symbol-component bits of
   cell (0,i). List the x-independent initial-row clauses (blanks for i ≥ n, state/head bits at (0,0), other tapes)
   as part of D. State that |E| = O(u) for the plain tableau because the map uses only ±1 shifts, comparisons and a
   constant table.
5. Step 1 (line 59): encode circuits with dummy gates. Include the gate count and output index (O(log n) bits) in
   |K|. Reject forward or out-of-range references.
6. Step 2 (line 61): "for each i < n, evaluate K at every component variable of cell (0,i)".
7. Step 3: add the guard for out-of-range clause indices.
8. Step 4: say "delete tautological and repeated clauses". Step 5: brute-force when M ≤ 1 or fewer than 4 variables
   occur.
9. Lines 76–79: rewrite the model remark. W's time is counted in the steps of V_M. The simulation overhead goes into
   A_FS^T, hence into a, not into W.
10. Lines 95–97: define v(n) := 2t(n) + ⌈c log n⌉ + c' exactly (padding the variable set), and prove c₃ ≤ 3.
11. Line 103: delete the garbled bound and keep n(m) = Θ(m log^{3/2} m). Add "output 0 if φ_z is unsatisfiable or n is
    below the refuter threshold".
12. §5, lines 125–127: **remove the novelty claim.** Cite Cruz note 02 (23/25 Nov 2026), Thm 1 and its abstract's
    n√log n case, as the prior statement and proof, and Tomar arXiv 2612.00720 Cor. 5.38 as a citing work. Recast
    the draft as an independent re-derivation via the Chen/CLW refuter with the explicit constant 36aCε < 1. Add that
    Theorem A is an immediate corollary of Cruz Thm 1 under (H_A), because M ≤ 5V.
13. §5, "Same ε" bullet: keep it, but note the a.e. version also needs the guess bound to fix b = 50εa. This does not
    change the condition on ε.
14. Status line: record this review and the Cruz prior work.
