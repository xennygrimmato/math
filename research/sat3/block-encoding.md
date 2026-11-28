# block-encoding: does large arity remove the log log n? (a 3-CNF as 2^{o(n)} tensor networks with O(n) edges)

28 Nov 2026. Machine-generated, not refereed; nothing here has been checked by a person. Tags: **[K]** quoted,
with location; **[R]** proved here (argument given in full); **[D]** derived here, unreviewed, resting on the cited
inputs; **[N]** numerical (script named); **[C]** conjecture; **[X]** dead, with the reason.

Sources. S–S = Strassle–Subercaseaux, "Simulating Nondeterministic Turing Machines in Subexponential Deterministic
Time", arXiv:2611.11832v1 (HTML version, read 28 Nov 2026; theorem and section numbers of v1). OA-ETH =
`S/oaeth/quantitative-reduction.tex` (line numbers), S = the directory `pb` of the session scratchpad. AN-ETH =
`S/aneth/paper.txt` (line numbers). Repo notes: `research/sat3/loglog.md` (diagnosis, Example H, Propositions S1, S2),
`research/ports/note-contracting-eth.md` (Theorem R). Scripts: `research/sat3/blockenc/` (§9).
Notation: n variables, m = Dn clauses, log = log₂, e = 1/√log n, Δ_ar = the arity bound (n^{9/10} in S–S).

## 0. Verdict

**No route gives 2^{O(n/√log n)} for all 3-CNFs of density ≤ polylog(n), and none improves the factor log log n.**
The idea was tested on the four routes of the brief. What is established:

1. **The count of the brief is right, with the constant** [R] (§2, Theorem 1). If the constraints talk about the
   variables of the formula (no auxiliary bits), every clause that has a critical assignment must lie inside one
   constraint scope (Lemma C), and in an expanding formula no set of at most n^{0.9} variables contains more than
   (1/2 + o(1)) clauses per variable (Lemma Sp). So the incidences are ≥ (2 − o(1))·m = (2 − o(1))·D·n, against 3m
   for clause vertices and (2 + o(1))·m for the best grouping. Arity n^{0.9} saves the factor 3/2 and nothing else.
   This holds for random negative-monotone 3-CNFs and for Example H. Constraints on pairs or triples of blocks cost
   (n/b)²/2 incidences per variable for blocks of size b: O(1) only when b = Ω(n) (§3).
2. **Branching does not repair it** [R] (§4). A cover of the solution set by N subcubes whose residual formulas are
   encoded with ≤ Cn incidences needs N ≥ 2^{Ω(n·log(D/C)/√D)} (Theorem 2); the same bound holds for N pieces that
   are density-1 circuit-CSPs (boxes; Proposition B). Both exceed 2^{n/√log n} for D₀C ≤ D ≤ c·log n·(log log n)²,
   and above that range the negative-monotone family is easy by enumeration, so the range is the right one for that
   family. Pieces that are arbitrary circuit-CSPs of density C ≥ 2 on the same variables are **not** excluded: I can
   prove only N ≥ 2^{Ω(n/(C·Δ_ar))} [D]; in the natural finite core problem the density decays slowly, if at all,
   when the incidences are not limited (§4.4, [N]), so a proof has to use the budget. Conjecture S3 (§4.4).
3. **Route 1 (their machine route) is closed for general formulas** [R]/[D] (§5). A uniform verifier has to read the
   formula, so t ≥ m·log n and the exponent is of order ≥ m·√log n. Hardwiring the formula turns the verifier into a
   non-uniform circuit-CSP, and then item 1 applies: a p-pass streaming verifier whose memory holds variable values
   needs p ≥ (1 − o(1))·D passes on random φ_H. One pass, or several passes in the same order, is subsumed by
   dynamic programming in 2^{O(n^{0.9})}.
4. **Route 3 (a lower bound with auxiliary edges) is out of reach, for stated reasons** [R] (§6). Without a pointwise
   condition the minimum is σ = 0. With it: (i) every argument by ranks or communication across cuts stops at σ ≥ n
   (an explicit n-edge graph meets all cut conditions of every function); (ii) counting fails because one vertex of
   degree n^{0.9} has 2^{2^{n^{0.9}}} tensors; (iii) a bound σ = ω(n) for an explicit formula would be a superlinear
   lower bound for Boolean circuits. What exists is the lower bound of item 1 (no auxiliary bits) and the one of
   `loglog.md` §6.3 (clause-mark model, Θ(n log D)).
5. **The idea is not new relative to AN-ETH** [K] (§6.4). Appendix D of AN-ETH is already "many networks (profiles),
   big nodes that hold variables privately, edges = shared bits"; its cost is the n·log D of the diagnosis. What is
   new in S–S is a setting in which every bit has one writer and one later reader, so density 2 is automatic. A CNF
   variable has D readers.
6. **What S–S's technique does give for SAT** [D] (§7): #SAT in 2^{O(pn/√log n)} at any clause density for conjunctions
   of p sub-formulas of pathwidth ≤ n^{0.9}/2, each in its own variable order (in general: whenever a cover with O(n)
   incidences exists); and 2^{O(n/(log n)^{3/2})} for the CNFs that Cook–Levin produces from machines.
7. **Item 4** [D] (§8): contracting over a field of characteristic 0 ⇒ NTIME[t] ⊆ DTIME[2^{O((t log t)^{1−δ})}] for
   every δ < 187/(5H+187) (S–S Theorem 3 ∘ Theorem R(b)), and ⊆ DTIME[2^{O(t^ρ (log t)^{1+ρ})}], ρ = H/(H+187), if the
   sparsification inside R(b) is skipped. For power savings the block technique of S–S is not needed (classical
   quasilinear Cook–Levin gives the same exponent). Also: Weak ETH ⟺ "for every δ > 0 some NTIME[t] ⊄
   DTIME[2^{t^{1−δ}}]".

**The missing statement** is the one named in `loglog.md` §10: a contraction theorem that charges per bit and not per
reader. In the language of Theorem D.1: the theorem with *hyperedges* (a bit read by up to polylog vertices counts
once). With it the target is immediate (§6.5); the large arity of D.1 does not substitute for it.

Odds that the target follows from D.1 as a black box plus an encoding of the kind studied here: below 1%.

## 1. What Theorem D.1 charges for

**[K] OA-ETH** `quantitative-reduction.tex` l.26–49 (Theorem "Boolean tensor contraction"): "a bipartite tensor
network with at most Cs edges and maximum degree at most ⌈s^{9/10}⌉ […] the number of vertices is bounded by a fixed
polynomial in s […] its entry can be computed from the description in time (s+ℒ)^b 2^{A s^{9/10}} and space (s+ℒ)^b.
Then the contraction can be computed deterministically in (s+ℒ)^{O(1)} 2^{O(s/√log s)} bit operations". l.23–24: "We
measure the size of the network by its number of edges." The fixed-density proof (l.67–98) uses one vertex per
clause and a tree of equality tensors per variable: "There are at most km clause ports. The graph has O_k(n+m) edges".

**[K] S–S.** Definition 1.2: the density of a circuit-CSP is (1/n)·Σ_j |S_j|. Fact 1.3: "Circuit-CSP over n variables
with arity at most n^{9/10} and constant density can be solved in time 2^{O(n/√log n)} poly(|Φ|)". §6 (proof of Fact
1.3): one vertex per constraint, one equality vertex per variable, "since the density is constant, we have
Σ_j |S_j| = O(n)". Lemma 2.1(ii): each Φ_ℓ "has O(t(n)) variables, arity O(b(n)), density at most 2", and §2.1:
"Notice also that each variable is shared among at most 2 circuits. This means the density of our circuit-CSP is at
most 2." The 2^{O(t/b)} networks come from the head patterns π ∈ {L,S,R}^{(t/b−1)×d}.

**[R] Consequences of the statement.**
- *Free:* arity up to s^{9/10}; the content of a vertex tensor (it may depend on the whole formula); variables that
  only one vertex needs (the vertex sums over them: 2^{s^{9/10}} terms is within the time allowed for an entry);
  auxiliary vertices; polynomially many vertices.
- *Paid:* edges, that is, (bit, vertex) incidences. A bit read by d vertices is an equality vertex with d edges, or a
  tree with d − 1 internal edges and d ports. S–S's density is the same count.
- So the idea of the brief is: find, for each of 2^{O(en)} "patterns", a network with O(n) incidences whose value,
  summed over the patterns, is #φ.

## 2. Encodings on the variables of the formula

An *FI encoding* of φ with arity Δ_ar is a family of scopes S_1,…,S_r ⊆ vars(φ), |S_j| ≤ Δ_ar, with functions f_j on
{0,1}^{S_j} with values in a commutative ring, such that ∏_j f_j(x|S_j) = [x ⊨ φ] for every assignment x. (A
circuit-CSP on the variables of φ with the same solution set is the case of 0/1 values. "FI": every edge carries the
value of a variable.) Its size is Σ_j |S_j|.

**Lemma C (critical sets) [R].** Let (S_j, f_j) be an FI encoding of φ. Let α ⊭ φ and let W be a set of variables
such that α^w ⊨ φ for every w ∈ W (α^w = α with w flipped). Then W ⊆ S_j for some j.

*Proof.* Suppose every S_j misses some w_j ∈ W. Then f_j(α|S_j) = f_j(α^{w_j}|S_j), and this is a unit of the ring,
because ∏_i f_i(α^{w_j}|S_i) = 1. So ∏_j f_j(α|S_j) is a unit, not 0. ∎
(`critical_lemma.py`: 4500 instance/scope pairs, n ≤ 10, no violation; in negative-monotone formulas every clause
triple is critical [N].)

Call a clause *critical* if such an α exists with W its variable set. In a negative-monotone 3-CNF
φ_H = ⋀_{e ∈ H} (¬p ∨ ¬q ∨ ¬r) (H a 3-uniform hypergraph; solutions = independent sets of H) every clause is critical:
take α = 1_e. In Example H(n, Δ) (`loglog.md` §6.1) every clause of a bundle whose 2Δ y-variables are distinct is
critical: guard false, both y-literals false, the other guards true, the other clauses of the bundle satisfied by
their own variables. That is all but O(Δ³) clauses in expectation.

**Lemma Sp (small sets are sparse) [R].** Let H have m = Dn edges, drawn independently and uniformly from the triples
on [n], let 0 < γ < 1 and D ≤ n^{γ/2}, and let ω → ∞ slowly. With probability 1 − O(ω^{−3}), every S ⊆ [n] with
|S| ≤ n^{1−γ} contains fewer than c|S| edges, where c is the solution of γ(2c − 1) log n = log(eω) + c·log(eD/c); so
c = 1/2 + O((log D + log ω)/(γ log n)). The same holds with "at least two vertices of the edge in S" and
c′ = 1 + O((log D + log ω)/(γ log n)), and for the clause hypergraph of Example H with Δ in place of D.

*Proof.* Fix S with |S| = v. An edge lies in S with probability ≤ (v/n)³, so P[≥ cv edges in S] ≤ (e·Dn·(v/n)³/(cv))^{cv}
(the bound (eA/k)^k is decreasing in k for k > A). There are ≤ (en/v)^v sets, so the union over S of size v is at most
B(v)^v with B(v) = e·(eD/c)^c·(v/n)^{2c−1} ≤ B(n^{1−γ}) ≤ 1/ω, and Σ_{v ≥ 3} ω^{−v} ≤ 2ω^{−3}. For two vertices in S
the probability is ≤ 3(v/n)² and B′(v) = e·(3eD/c′)^{c′}(v/n)^{c′−1}. For H(n, Δ): a clause of a guard in S lies in S
with probability ≤ (2v/n)², at most vΔ clauses have their guard in S, and the bracket has the same form. ∎
(`counts.py` (1): c = 0.526–0.574 at n = 2^{1024}, 0.506–0.520 at n = 2^{4096}; the bound is asymptotic, at
n = 2^{64} it says nothing [N].)

**Theorem 1 [R].** Let φ be φ_H for a random H as in Lemma Sp, or Example H(n, Δ) with Δ ≤ n^{γ/2}. With high
probability:
(a) every FI encoding of φ with arity ≤ n^{1−γ} has size ≥ m_crit/c ≥ (2 − o(1))·m, where m_crit = m − o(m) is the
number of critical clauses;
(b) there is one of size ≤ 2m + m/L + n with arity ≤ 2L·d_L + 1, d_L = O(D + log n) the maximum degree of the line
graph, for every L ≥ 1 (so (2 + o(1))·m).

*Proof.* (a) By Lemma C each critical clause lies in a scope; by Lemma Sp a scope S_j contains fewer than c|S_j|
clauses. (b) Split a spanning forest of the line graph of H into connected parts with at most d_L·L clauses, and at
least L clauses unless the part is a whole component (there are at most n components); a connected set of k clauses
has at most 2k + 1 variables. Take these variable sets as scopes, with f_j the conjunction of the clauses of the
part. ∎

So the count in the brief ("grouping clauses into constraints cannot bring the incidences below about n·D") is
verified: the truth is (2 ± o(1))·D·n for expanding formulas, at every arity n^{1−γ}. In OA-ETH's clause network the
count is 3m (plus the equality trees). *The regime where grouping gives O(n)* is exactly the regime where a cover of
the clauses by sets of ≤ n^{0.9} variables with bounded overlap exists; this is not treewidth (a cover whose scopes
form a path or tree with small adhesions has treewidth ≤ n^{0.9} and is solved by dynamic programming anyway), it is
the "locally dense, globally sparse" class of §7.

*Remark (signs).* For a random 3-CNF with random signs and D above the satisfiability threshold the constant 0 is an
FI encoding with one empty-scope factor, and Lemma C is void. A lower bound on encodings is meaningful only on
families with many solutions; the hypergraph statement (Lemma Sp) does not depend on the signs.

## 3. Blocks

Partition the variables into K = n/b blocks of size b. A clause meets at most three blocks.

| encoding | incidences per variable | O(1) when |
|---|---|---|
| a constraint per block triple that holds a clause (full information on the triple) | (n/b)²/2 once b ≥ (n²/D)^{1/3} (all triples hold clauses) | b = Ω(n) |
| a constraint per clause, or per connected group of clauses | between 2D(1 − o(1)) and 3D | D = O(1) |
| marks (AN-ETH App. D): blocks hold their variables, wires say which clauses are violated | Θ(log D) | D = O(1) |

[R] for the first two lines (the first is a count: (n/b)³/6 triples, arity 3b; a block triple holds ≈ 6Db³/n² clauses,
fewer than 3b for b ≤ n/√(2D), so full information on a triple is cheaper than its clauses only for b > n/√(2D));
[K] for the third (AN-ETH l.739–745). At b = n^{0.9}/3 the first line is 4.5·n^{0.2} (`counts.py` (2)). The example
of the brief (a constraint per pair or triple of n^{0.1} blocks, each variable in n^{0.2} constraints) is this line.
[X] for blocks: for b ≤ n/(2√D), in particular for every b ≤ n^{0.9}, block triples are no better than the
clause-by-clause encoding. At b = n/c they cost c²/2 per variable, but arity n/c is outside Theorem D.1 (an entry of
such a tensor already costs 2^{Ω(n/c)}), and with arity s/polylog(s) in place of s^{9/10} the total would still be
n·polylog(n).

## 4. Branching on the same variables

Throughout, H is a random 3-graph with m = Dn edges, φ = φ_H, I(H) its independent sets = SAT(φ), and N pieces
P_1,…,P_N ⊆ I(H) cover I(H) (for counting they would be disjoint; the bounds hold for covers). Two facts about H,
each with probability 1 − o(1): (F1) for a ≥ a₀(D) every set of an vertices spans ≥ D a³ n/2 edges (Chernoff and a
union bound; needs D a² ≥ 8 ln(e/a)); (F2) for θ = 1/(4√D) and k = (7/8)θn, the number of independent k-sets is
≥ (1/2)·C(n, θn)/C(n, θn/8) (at least half of the θn-sets span ≤ 2Dθ³n = θn/8 edges; delete a vertex of each).

### 4.1 Restrictions: guess some variables, encode the rest

**Theorem 2 [R].** Let each piece be a subcube (a partial assignment ρ_i) such that the restricted formula φ|ρ_i
(satisfied clauses removed, false literals deleted) has an FI encoding of size ≤ Cn and arity ≤ n^{1−γ}. Then, for
D ≥ D₀·C, N ≥ 2^{c₁·n·log(D/C)/√D} with an absolute c₁ > 0.

*Proof.* Let ρ fix X₁ to 1 and X₀ to 0, let Z be the free variables that complete an edge with two vertices of X₁
(they are 0 in every solution of the piece), and V* the remaining free variables. If X₁ is not independent the piece
is empty. An edge e ⊆ V* is a 3-clause of φ|ρ. It is critical there (α = 1 on e ∪ X₁, 0 elsewhere) unless another
edge shares two vertices with e; such edges number O(D² log n) = o(n) with high probability. By Lemma C and Lemma Sp
the encoding has size ≥ (e(H[V*]) − o(n))/c, so e(H[V*]) ≤ (cC + o(1))·n ≤ Cn, and by (F1) |V*| ≤ a·n with
a = (2C/D)^{1/3}. The piece contains only independent sets x with X₁ ⊆ x ⊆ X₁ ∪ V*, hence at most
C(an, k) independent k-sets (k ≤ an/2). By (F2), log N ≥ θn·[(7/8)·log(7/(8ea)) − (1/8)·log(8e)] − 1, and
log(1/a) = (1/3)·log(D/2C). ∎

Consequences. (i) Guessing a 1/√log n fraction of the variables and grouping the residual formula (the question of
the brief) is the case of subcubes of codimension ≤ en; the theorem allows any decision tree. (ii) 2^{en} pieces
suffice only if log(D/C)/√D ≲ 1/√log n, i.e. D ≳ log n·(log log n)². For such D the family φ_H is easy for another
reason: |I(H)| ≤ 2^{O(n·log^{3/2}D/√D)} (first moment), so all solutions can be listed within 2^{O(en)} once
D ≳ log n·(log log n)³. (iii) For Example H the analogous threshold is Δ ≈ √log n·log log n (`loglog.md` §6.2, third
line of the table: publish the false guards); I have not redone the count of Theorem 2 for H. [D] for (iii).
(`counts.py` (3) evaluates the bound; its constants are poor.)

### 4.2 Pieces that are boxes (circuit-CSPs of density 1)

**Proposition B [R].** Let each piece be a box: a partition of the variables into blocks of size ≤ n^{1−γ} (its own
partition) and a set A_j of assignments for each block, with ∏_j A_j ⊆ I(H). Then N ≥ 2^{c₁·n·log D/√D} for D ≥ D₀.

*Proof.* Let Z be the set of variables that are 0 in the whole box. If an edge {p, q, r} has its vertices in three
different blocks and none in Z, choose in each of the three blocks an element of A_j with the vertex set to 1; the
combination is in the box and contains the edge. So Z meets every edge that meets three blocks. Edges with two
vertices in one block number ≤ c′n (Lemma Sp, second form). So V∖Z spans ≤ c′n edges, |V∖Z| ≤ (2c′/D)^{1/3}n by (F1),
and the count of Theorem 2 applies with C = 1. ∎ (`facet_box.py` (A): the zero set meets all cross edges in all 33760
boxes of 40 instances with 3 blocks of 2, and in 600 greedy maximal boxes [N].)

### 4.3 Arbitrary pieces of density C: what can be proved

Let a piece be SAT of a circuit-CSP Ψ on the variables of φ with scopes of size ≤ Δ_ar and Σ_j|S_j| ≤ Cn,
SAT(Ψ) ⊆ I(H). Call an edge *seen* if two of its vertices lie in one scope; at most c′Cn edges are seen (Lemma Sp).

**Lemma U (unseen edges) [R].** If e = {p, q, r} is not seen, then for every assignment y of the other variables the
fibre {t ∈ {0,1}^e : (t, y) ∈ SAT(Ψ)} is a subcube contained in a facet x_v = 0, v ∈ e. In particular it contains at
most one of the three points of weight two.

*Proof.* With y fixed every constraint depends on at most one of x_p, x_q, x_r, so the fibre is a product
X_p × X_q × X_r. It does not contain 111, so one factor is {0}. ∎ (`facet_box.py` (B) [N].)

For a box the facet does not depend on y (this is Proposition B). In general it does, through scopes that contain
one vertex of e and many other variables.

**Proposition T [D].** N ≥ 2^{Ω(n/(C·Δ_ar))} for D ≥ D₀C. *Sketch.* Take W a random set of density √(λ/3D) and
M(W) the edges that are isolated in H[W]; |M(W)| = Θ(n/√D), a fixed piece sees a fraction O(C/D) of it, and the
number of pairs of edges of M(W) met by a common scope is ≤ Σ_j |S_j ∩ W|² ≈ (λ/3D)·Δ_ar·Cn. Turán's bound gives a set
I of Ω(n/(CΔ_ar)) unseen edges no two of which meet a common scope. On them SAT(Ψ) is a product (as in Proposition S2
of `loglog.md`), each factor has one of the three weight-two points (Lemma U), and the measure "W, then two vertices
of each edge of M(W) uniformly" gives each piece mass ≤ 3^{−|I|}. Concentration over W is not written out. ∎

At Δ_ar = n^{0.9} this is 2^{Ω(n^{0.1}/C)}: far below 2^{en}. So **pieces that are arbitrary circuit-CSPs of density
≥ 2 on the same variables are not excluded** [open]. For Δ_ar ≤ polylog it reproduces the form of Proposition S2.

### 4.4 The finite core, and why it does not settle the question

Take u disjoint unseen edges and the 3^u points F with two ones on each. Constraints that see one variable of every
edge, with any acceptance sets, define a set A; it is valid if no point of A has a full edge. How large can A ∩ F be?
Lemma U gives one point per axis line (≤ 3^{u−1}). Exact maxima for the family of *all* 3^u selections
(`unseen_core.py`, MaxSAT, [N]):

| u | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| max size of A ∩ F (of 3^u) | 1 | 2 | 6 | ≥ 16 |
| max size of A (of the 7^u patterns without a full edge) | 4 | 20 | ≥ 112 | |

(Exact values by MaxSAT; the entries "≥" are from the randomised search `unseen_lower.py`, the exact runs did not
finish.) The density in F is 1/3, 2/9, 2/9, ≥ 0.198, and 20 > 16 = 4², 112 > 64 = 4³ show that boxes are far from
optimal among valid pieces. So with unlimited incidences the per-edge loss shrinks: (2/9)^{1/3} = 0.61 at u = 3,
≥ (16/81)^{1/4} = 0.67 at u = 4, against 1/3 for a box. But the family of all selections uses 3^{u−1} incidences
per variable (9 at u = 3, 27 at u = 4). Cheaper examples: constraints whose scopes partition the visible vertices
form a box (one point of F, Proposition B); two constraints per edge, each seeing all edges, give two cross-disjoint
families (one point); parity-type sets of size 2^{u−1} use u + 1 constraints on a window of u edges, that is about
u/3 incidences per variable for a per-edge density (2/3)·2^{−1/u}. Whether the per-edge density can tend to 1 as u
grows, at any cost, I do not know; if it cannot, pieces of every density are excluded for D ≪ log n. A proof for
pieces of bounded density would use the incidence budget together with the validity on points outside F; I have
no proof and no counterexample.

**Conjecture S3 [C].** For every C there is c(C) > 0 such that N pieces as in §4.3 need N ≥ 2^{c(C)·n/√D} for
D ≥ D₀(C). (Evidence: the two special cases Theorem 2 and Proposition B, and the small data above. Weak. The
parity example (`facet_box.py` (C): valid for u ≤ 6 [N]) covers the points of F with zeros at p or q only by two
pieces per window of u edges, so on that sub-family c(C) = O(1/C) is the most one can hope for.)

This question is about encodings without auxiliary bits, so even a full answer would not decide Route 2 with
auxiliary variables (§6).

## 5. Route 1: the machine route and streaming verifiers

**Uniform verifier [R].** Let M be one nondeterministic multitape machine that accepts ⟨φ⟩ iff φ is satisfiable, in
time t. S–S Theorem 1 is stated for t ≥ (input length), and |⟨φ⟩| ≥ log(number of formulas) = Θ(m log n) for
m ≤ n². So its exponent t/√log t is at least of order m·√log n: worse than n already for m = n. (A quasilinear
verifier exists, so t = m·polylog(m) is also what the route gives.) [X]

**Hardwired formula.** If the constraint circuits may depend on φ, the machine is non-uniform and Lemma 2.1 of S–S is
not used; what remains is its output format, a circuit-CSP. The streaming model of the brief: the assignment is read
in p passes; in pass ℓ in the order π_ℓ, in blocks of b ≤ n^{0.9} variables; between consecutive blocks s ≤ n^{0.9}
bits of memory are passed. This is a circuit-CSP with pn/b constraints of arity ≤ b + 2s and
p·n + p·(n/b)·s ≤ 2pn incidences.

- *One order* [R]. If all passes use the same order and blocks, the p memories at a block boundary form one state of
  ps bits, and a dynamic program over block boundaries counts solutions in 2^{ps + b}·poly: 2^{O(p·n^{0.9})}, without
  any contraction theorem. In particular the one-pass verifier (memory = one-way communication across prefix cuts,
  i.e. bounded "linear cut-rank") is subsumed. The contraction theorem matters only when the passes use different
  orders, as the tapes of a machine do.
- *Memory that holds variable values* [R]. Then the verifier is an FI encoding of size ≤ 2pn, and by Theorem 1
  p ≥ (1 − o(1))·D for random φ_H and for Example H (D = Δ/2 there). Conversely three times the maximum number of
  occurrences of a variable is enough for every formula (split the clauses into sets of variable-disjoint clauses;
  such a set has pathwidth 3 in a suitable order).
- *Arbitrary memory, each pass checks a sub-formula* [D]. A sub-formula with a prefix cut crossed by X clauses has an
  induced matching of Ω(X/poly(D, log n)) crossing clauses, hence cut rank 2^{Ω(X/poly)}; so memory n^{0.9} forces
  cutwidth n^{0.9}·polylog, pathwidth of the same order, a cover of size 2n by scopes of that size (§7), and by
  Lemma Sp at most (1 + o(1))·n clauses per pass: p ≥ (1 − o(1))·D for random φ_H.
- *Arbitrary memory, arbitrary passes* (the accepted sets of the passes are not sub-formulas, and bits may be
  guessed): this is the general network of §6. [open]

**Patterns.** In S–S the 2^{O(t/b)} patterns record which block each epoch touches, which depends on the run. For a
verifier of a fixed formula the analogue is that the wiring depends on O(en) bits of information about the
assignment: 2^{O(en)} pieces. With restrictions as pieces this is Theorem 2; with boxes, Proposition B; AN-ETH's
profiles are a third instance (§6.4).

**Quantities.** Example H(n, Δ): FI encodings (2 − o(1))·m = (1 − o(1))·nΔ incidences; passes ≥ (1 − o(1))·Δ/2 (memory holding variable values);
uniform machine t ≥ (nΔ/2)·log n. Random density D (negative-monotone or planted, so that clauses are critical):
(2 − o(1))·Dn; passes ≥ (1 − o(1))·D. A layout with O(n) cross-block information in the FI sense exists iff the
clauses have a cover with O(n) incidences (§7).

## 6. Route 3: auxiliary edges, and why no lower bound is available

Now edges may carry arbitrary bits and tensors are arbitrary.

**6.1 The condition has to be pointwise [R].** One isolated vertex with the scalar #φ is a network with σ = 0; its
entry takes 2^{O(n)} time to compute, and a proof that no network with σ ≤ Cn and entries computable in 2^{O(σ^{0.9})}
has value #φ would be a time lower bound for #SAT. A structural lower bound needs a condition such as: the network
has a leg for each variable, and for every assignment x the contraction with the legs fixed to x is [x ⊨ φ]
(*pointwise exact*). All encodings in the three papers are of this kind, per pattern or profile.

**6.2 Ranks and communication across cuts stop at n [R].** For a pointwise exact network and a bipartition (A, B) of
the variables, every bipartition of the vertices has cost (edges cut, plus legs on the wrong side) ≥
log rank_{A|B}[x ⊨ φ]; this is the inequality that rank arguments and two-party communication bounds across a cut
give.
*Claim:* the graph G_K with K vertices, n/K legs at each, and β = ⌈2n/K²⌉ parallel edges between every two vertices
(n + O(K²) edges; degree ≤ 3n/K + K) has cost ≥ min(|A|, |B|) for every (A, B) and every vertex bipartition. *Proof.*
Let k vertices be on the A-side, k ≤ K/2, with a_v legs of A and b_v legs of B at v. The cost is
Σ_{v on A-side} (b_v + β(K − k)) + Σ_{v on B-side} a_v ≥ Σ_v a_v = |A|, because β(K − k) ≥ n/K ≥ a_v. The case
k > K/2 is symmetric. ∎ Since log rank ≤ min(|A|, |B|) for every function, no argument of this kind proves σ > n +
o(n), for any φ. (`loglog.md` §8 has the same conclusion for cut and tensor rank in the clause-mark setting.)
In communication terms: among K parties with private inputs the total communication of any function is ≤ n (send
everything to one party); what forbids this protocol in a network is only the degree bound, so the question is one
about wires in circuits with arbitrary gates of fan-in n^{0.9}, not about communication.

**6.3 Counting and circuits [R].** (i) Pointwise exact networks with W edges, degree ≤ d and entries from a set of q
values number ≤ W^{O(W)}·q^{2^d·W}. For d, q = O(1) this is 2^{O(W log W)}, and there are 2^{Θ(Dn log n)}
negative-monotone 3-CNFs with Dn clauses, so most of them need W = Ω(Dn) (the count of `loglog.md` §7). For
d = n^{0.9} the bound is void: one vertex has 2^{2^{n^{0.9}}} tensors. (ii) A circuit with S gates of fan-in 2 for the
function x ↦ [x ⊨ φ] is a pointwise exact network with O(S + n) edges (a vertex per gate, equality trees for
fan-out, the output fixed to 1), with exactly one nonzero term per satisfying assignment. So a proof that an
*explicit* formula with n·polylog clauses needs σ = ω(n) would give a superlinear circuit lower bound for an explicit
function; the known explicit bounds are linear ([K], recalled, not re-read). For random formulas (i) already gives
circuit size Ω(Dn), so no barrier of this kind applies, but (i) is the only method and it does not survive large
arity.

**6.4 What auxiliary edges are known to buy [K].** AN-ETH l.739–745: "Appendix D uses a graph whose nodes hold
variables instead of clauses. The condition that no clause is violated is expanded by inclusion–exclusion over sets
of violated clauses […] the nodes need to agree only on which clauses are in the set […] This gives O(kn log ∆) bits
on the edges." Step 3 (l.2281–2300): "Distribute the variables over the nodes a ∈ [g], at most ⌈n/g⌉ to each […] A
setting z_a has a value bit for each variable at a and a mark bit for each object that touches a […] Every nonzero
term belongs to exactly one profile". So AN-ETH's network already has the three features of the idea: nodes of size
n/g that hold their variables privately, edges that carry only shared information, and a sum over many networks
(profiles; I count 2^{O(g² log n)} of them [D]). OA-ETH's dense case (l.100–107, "encode a monomial by a subset of test–variable
incidences using O(n log log n) Boolean wires") has the same form and feeds Theorem D.1, whose degree bound is
⌈s^{9/10}⌉. Their cost Θ(n log D) is the best I know with auxiliary edges, and `loglog.md` §6.3 shows it is optimal for
Example H in the clause-mark model. Large arity is thus already used; it removes the factor D (Theorem 1 versus
marks), not the factor log D.

Three further attempts, all dead. (a) *Equality hubs:* a vertex of degree d + 1 for a bit with d readers has d + 1
edges; bundling b variables in one hub does not help, because the edges from the hub to a reader must determine the
reader's own variables (FI; Theorem 1). [X] (b) *Compressed needs:* a reader of the clause (x ∨ u ∨ w) needs u only
if x is false; coding the set of needed positions is the mark scheme, n·log D. For balanced literals the conditional
needs have constant entropy per clause. [X] (c) *Batching a block triple:* the three-party tensor of the N_t clauses of
a triple is a product of N_t tensors of rank 2; a triangle of pairwise bonds needs ≥ 3N_t/2 bits by cut ranks, the
path uses 2N_t; the sum over triples is Θ(Dn) unless bits are shared between triples, which is the hyperwire
question. [X]

**6.5 The equivalent missing theorem [R for the implication].** *(D.1-H)*: Theorem D.1 for networks in which a bit
lives on a hyperedge incident to at most (log s)^{O(1)} vertices, with at most Cs hyperedges and degrees ≤ s^{9/10}.
(D.1-H) ⇒ the target: branch on the < en variables that occur more than 3D/e times; the variables are the
hyperedges, the clauses the vertices, s = n. Restricted to bounded-arity tables (D.1-H) is the statement (HW) of
`loglog.md` §7, which is equivalent to the target for #CSP. Replacing each hyperedge by an equality vertex gives
D.1 with s = 3m: this substitution is where the factor D of the clause network comes from, and the marks bring it
down to log D, not to 1.

## 7. What the S–S technique gives for SAT

**Proposition P (coverable formulas) [D, from Fact 1.3 / Theorem D.1].** Let φ be a CNF on n variables whose clauses
are covered by scopes S_1,…,S_r with |S_j| ≤ n^{9/10} and Σ_j |S_j| ≤ Cn (each clause inside a scope). Then #φ is
computed in 2^{O_C(n/√log n)}·poly(|φ|), whatever the number of clauses. With branching: the same if this holds for
the residual formulas of 2^{O(en)} restrictions that cover the solutions.

*Proof.* The scopes with the conjunctions of their clauses form a circuit-CSP of density ≤ C and arity ≤ n^{0.9}. ∎

**Corollary (a streaming-space parameter) [D].** Let φ = φ_1 ∧ … ∧ φ_p and let φ_ℓ have vertex separation number
(pathwidth) ≤ w ≤ n^{0.9}/2 in some order π_ℓ of the variables. Then φ has a cover of size ≤ 2pn and arity ≤ 2w, and
#φ is computed in 2^{O(pn/√log n)}. *Proof.* Cut π_ℓ into blocks of w variables; the scope of a block is the block
together with the variables that are live at its left end. A clause lies in the scope of the block of its last
variable. ∎ For p = 1 this is weaker than dynamic programming (2^{O(w)}). For p ≥ 2 and different orders the
treewidth of φ can be Θ(n) (two paths in unrelated orders already give an expander-like graph), the clause density is
unbounded (up to w² clauses per variable), and the bound 2^{O(pn/√log n)} has no log D. The general bound
n·log(2 + D)/√log n gives nothing here when D is a power of n. This is the SAT-side content of S–S: *bits with a
bounded number of readers, readers of size up to n^{0.9}*.

**CNFs produced from machines [D].** Let φ be the classical quasilinear Cook–Levin formula of a nondeterministic
multitape machine M on input x with time bound t ([K] S–S §1: "a 3-CNF formula over O(t log t) variables and
clauses"; the standard construction has n = Θ(t log t)). S–S Theorem 1 decides its satisfiability in 2^{O(t/√log t)} = 2^{O(n/(log n)^{3/2})},
given (M, x, t); the general algorithm gives 2^{O(n/√log n)} on the same formula. The formulas of S–S Corollary 2.2
with block size b ≤ t^{0.9} have n = Θ(t log b) variables, and each is decided, through its circuit-CSP, in
2^{O(t/√log t)} = 2^{O(n/(log b·√log n))}. So Tseitin variables of circuits whose wires have locality (one writer, O(1)
readers per block) are cheaper than generic variables by the factor log b. Recognising this structure in a CNF that
is not given with its machine is not addressed.

## 8. Item 4: transfers and the contracting hypothesis

**[K] S–S Theorem 3.** "Let t(n) ≥ n and 2 ≤ s(n) ≤ n/log n be growth functions. Suppose that 3-SAT over n variables
and O(n) clauses can be solved in time 2^{O(n/s(n))}, then NTIME[t] ⊆ DTIME[2^{O(t log s(t)/s(t))}]." (Growth
functions are time-constructible and non-decreasing, S–S §3.) Its proof (§4): Corollary 2.2 with block size b gives
2^{O(t/b)} 3-CNFs, "each φ_ℓ has O(t log b) variables and clauses"; the total time is
2^{O(t/b)}·2^{O(t log b/s(t log b))}, and b := s(t).

**Theorem R** ([K], `note-contracting-eth.md` §3.1, paraphrased): if the contracting hypothesis holds over a field of
characteristic 0, then (b) 3-SAT on n variables is decided deterministically in 2^{O(n^{1−δ})}·poly(input length), for
any δ < 187/(5H+187), H the constant of [AN] Thm J.4; (a) sum(z) of a τ-plain instance with |z| ≤ τ is computed with
2^{O(τ^{H/(H+187)})}·poly(τ) operations. Status there: the non-uniform form (advice of length poly, depending on n
only) is refereed; uniformity rests on one reader's audit.

**Corollary 4.1 [D].** Assume the contracting hypothesis over a field of characteristic 0, and let δ < 187/(5H+187)
be rational. For every growth function t(n) ≥ n,

  NTIME[t] ⊆ DTIME[2^{O(t^{1−δ}·log t)}] ⊆ DTIME[2^{t^{1−δ′}}] for every δ′ < δ,

by S–S Theorem 3 and Theorem R(b) as black boxes; the proof of Theorem 3 gives DTIME[2^{O((t log t)^{1−δ})}].

*Check of the composition.* s(n) := max(2, ⌊n^δ⌋) is a growth function with s(n) ≤ n/log n for large n. Theorem R(b)
decides 3-SAT on n variables and O(n) clauses in 2^{O(n^{1−δ})}·poly(n log n) = 2^{O(n/s(n))}; R(b) has no restriction
on the number of clauses, so the hypothesis of Theorem 3 holds for every constant in "O(n) clauses". Theorem 3 gives
2^{O(t·log s(t)/s(t))} = 2^{O(t^{1−δ}·log t)}. Following its proof with s(N) = N^δ at N = O(t log b), b = ⌊t^δ⌋, gives
the slightly better 2^{O(t/b) + O((t log t)^{1−δ})}. *Clause counts:* the formulas of Corollary 2.2 have O(N) clauses,
so the sparsification inside R(b) is not needed (it is harmless). *The factor log s:* it is the log b of the
Pippenger–Fischer circuits of the blocks, N = Θ(t log b); at b = t^δ it is δ·log t. *Uniformity:* as for Theorem R; the
advice G_v of the refereed form depends only on N, hence only on t(n) and the machine, so the refereed statement is
NTIME[t] ⊆ DTIME[2^{O((t log t)^{1−δ})}]/poly(t). ∎

**Corollary 4.2 [D] (better exponent; combines refereed steps of the note, unrefereed as such).** Under the same
hypothesis, with ρ = H/(H+187): NTIME[t] ⊆ DTIME[2^{O(t^ρ·(log t)^{1+ρ})}], so δ′ can be any number below
187/(H+187) (0.407 at H = 272, against 0.121 in Corollary 4.1; `counts.py` (4)).

*Proof.* The "one leaf" step of the note (§3.5) turns a 3-CNF with n variables and m clauses into a τ₀-plain instance
with τ₀ = O(n + m log n), whose sum is #SAT; with Theorem R(a) this decides 3-SAT with O(n) clauses in
2^{O((n log n)^ρ)}, i.e. 2^{O(n/s(n))} with s(n) = ⌊n^{1−ρ}/(log n)^ρ⌋. Apply Theorem 3. ∎ (The number H ≥ 272 is not
explicit. Theorem R(a) is itself a statement about a machine model; a direct translation of multitape machines into
that model would give 2^{O(t^ρ·polylog)} without any CNF, and is not written out in the note.)

**Remarks.**
1. *The block technique is not needed for power savings* [D]. With s = n^δ the formulas of Corollary 2.2 have
   Θ(δ·t log t) variables, the same order as the classical formula with O(t log t) variables; plugging the classical
   formula into Theorem R(b) gives 2^{O((t log t)^{1−δ})} directly. S–S's gain is confined to s = n^{o(1)}, where
   log s ≪ log t.
2. *Theorem 2 of S–S (circuit-CSP solvers) does not combine with Theorem R* as stated: R gives nothing for constraints
   of arity n^{Ω(1)} beyond their expansion into clauses.
3. *Characteristic p* [D]. With Theorem C1-AN of the note (one-sided error, never accepts an unsatisfiable formula)
   the proof of Theorem 3 gives NTIME[t] ⊆ RTIME with one-sided error in time 2^{t^{1−δ′}}: accept iff some formula of
   the family is accepted.
4. *Weak ETH as a statement about machines* [D]. The following are equivalent: (a) Weak ETH fails (3-SAT on v
   variables in 2^{O(v^{1−δ})}·poly for some δ > 0); (b) there is δ > 0 with NTIME[t] ⊆ DTIME[2^{t^{1−δ}}] for every
   growth function t(n) ≥ n. (a) ⇒ (b) is Theorem 3 as in Corollary 4.1. (b) ⇒ (a): sparsify with parameter α < δ/4
   (the form used in the note, §3.5: 2^{O(v^{1−α} log v)} formulas with O(v^{1+4α}) clauses); satisfiability of a CNF of
   length L is in NTIME[L·polylog L] ([K], recalled, not re-read), hence in DTIME[2^{L^{(1−δ)(1+o(1))}}], and
   (1 + 4α)(1 − δ) < 1. So Corollary 1 of the note can be read as: if for every δ > 0 there is a growth function
   t with NTIME[t] ⊄ DTIME[2^{t^{1−δ}}], the contracting hypothesis fails over every field of characteristic 0.
5. *Counting.* S–S remark (Remark 1.4) that accepting paths can be counted "with some additional care"; not checked
   here, and not used.

## 9. Scripts (`research/sat3/blockenc/`, deterministic, fixed seeds)

| script / output | content |
|---|---|
| `critical_lemma.py` / `.out` | Lemma C: exhaustive closure test on 1500 formulas × 3 scope families (negative-monotone, signed, Example H); PASS. |
| `facet_box.py` / `.out` | (A) the zero set of a box meets all cross edges (exhaustive for 3 blocks of 2; greedy maximal boxes for 3 and 4 blocks of 3); (B) Lemma U on 400 random CSPs; (C) the parity example of §4.4 for u ≤ 6; PASS. |
| `counts.py` / `.out` | (1) the constants c, c′ of Lemma Sp; (2) incidences per variable of the encodings of §3; (3) the bound of Theorem 2 / Proposition B; (4) the exponents of §8. |
| `unseen_core.py` / `.out` | exact maxima of §4.4 by MaxSAT (python-sat, RC2), u ≤ 3 resp. 2. |
| `unseen_lower.py` / `.out` | lower bounds for u = 4 resp. 3 by randomised greedy and exchange search. |

## 10. What is used

Lemma C, Lemma Sp, Lemma U, Theorems 1 and 2, Proposition B and §6.1–6.3 are self-contained (Chernoff bounds, Turán's
bound and first-moment counts for random hypergraphs). Proposition T and the third bullet of §5 are sketches [D].
Proposition P and §7 use S–S Fact 1.3 (which S–S derive from OA-ETH Theorem D.1) as a black box. §8 uses S–S
Theorem 3 and Corollary 2.2, and Theorem R(a), R(b) and §3.5 of `note-contracting-eth.md` with their stated status.
No running-time claim for general 3-CNFs is made.
