/-
# Compiling the JMV decision-tree family into the classical row-C encoder circuit

This module discharges the **last** open hypothesis of the quantum row-C circuit layer
(`RowCCircuit.lean`): `rowC_sum_eq_amplitude` / `rowC_soundness` take a classical circuit
`c : rev_BCirc u g` together with `hpos : ∀ j t i, rev_eval c j (pos t i) = var j t i` and
`hspos : ∀ j t, rev_eval c j (spos t) = sgn j t`.  Here we PRODUCE such a `c`, `pos`, `spos` from
the imported Jansen–Melkebeek–Volkovich local reduction.

## What is imported vs. proved

`circuit-note/main.tex` `\cref{imp:jmv}` (JMV'15, Theorem 1 and the remark after it) is an
**imported** theorem: there EXISTS a polynomial-time map sending `x ↦ E_x : {0,1}^u → {0,1}^{3v+3}`,
`u = n+O(log n)`, `v ≤ a₁ n`, where each output bit of `E_x` is a decision tree of depth `O(1)` in
the bits of the clause index `j`, and `E_x(j)` lists the three variables and three signs of clause
`j` of a 3-CNF `φ_x` with `2^u` clauses.  The deep complexity content — that such a succinct local
reduction exists — is **not reproved here**; it is packaged verbatim as the structure `JMVData`.

What this file proves, `sorry`-free and with no new axioms, is the **mechanical** compilation of that
decision-tree family into our classical circuit type `rev_BCirc`, and its composition with the
committed pieces:

1. **Decision-tree model** (`jmv_DTree`, `jmv_dtEval`, `jmv_dtDepth`) and a verified tree compiler
   `jmv_build : jmv_DTree k → (s) → rev_BCirc k s → rev_BCirc k (jmv_bsz s T)` whose last wire
   computes `jmv_dtEval T` (`jmv_build_out`), preserving all earlier wires (`jmv_build_pres`), with
   `jmv_bsz s T = s + jmv_sz T` and `jmv_sz T ≤ 2^(dtDepth T + 2)` (`jmv_sz_le`).
2. **Family compiler** (`jmv_famCirc`, `jmv_famWire`, `jmv_famWire_spec`): `o` trees compile into one
   `rev_BCirc k (jmv_famSize D)` with `jmv_famSize D ≤ o·2^(d+2)` (`jmv_famSize_le`), exposing each
   tree's output wire.
3. **Capstone** (`rowC_fromJMV`, `rowC_fromJMV_soundness`, `rowC_fromJMV_twoCount`): from a `JMVData`
   instance alone, `rowC_sum_eq_amplitude` / `rowC_soundness` hold with `c` the compiled circuit, and
   the big circuit has `≤ 9·twoCount W + 18·(o·2^(d+2)) + (9(v+w) + 2u + 55)` two-qubit gates.

**The remaining hypothesis is ONLY `JMVData`** (= JMV's imported theorem, `\cref{imp:jmv}`); nothing
else about the reduction is assumed.  All helper names carry the prefix `jmv_`.
-/
import EthFollowup.Quantum.RowCCircuit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EthFollowup.Quantum

/-! ## Decision trees -/

/-- A binary decision tree querying input bits `Fin k`, leaves `Bool`. -/
inductive jmv_DTree (k : ℕ)
  | leaf (b : Bool)
  | node (i : Fin k) (t f : jmv_DTree k)

/-- Evaluate a decision tree on an input assignment. -/
def jmv_dtEval {k : ℕ} : jmv_DTree k → (Fin k → Bool) → Bool
  | .leaf b, _ => b
  | .node i t f, x => if x i then jmv_dtEval t x else jmv_dtEval f x

/-- The depth of a decision tree. -/
def jmv_dtDepth {k : ℕ} : jmv_DTree k → ℕ
  | .leaf _ => 0
  | .node _ t f => (max (jmv_dtDepth t) (jmv_dtDepth f)) + 1

/-- The number of classical gates the tree compiles to (a leaf is one `const`; a node is its two
subtrees plus the `3`-gate multiplexer `b ⊕ (c ∧ (a ⊕ b))`). -/
def jmv_sz {k : ℕ} : jmv_DTree k → ℕ
  | .leaf _ => 1
  | .node _ t f => jmv_sz t + jmv_sz f + 3

/-- The size of the circuit obtained by compiling `T` on top of a circuit of size `s` (nested to
match the construction `jmv_build` exactly, so types are definitionally equal). -/
def jmv_bsz {k : ℕ} (s : ℕ) : jmv_DTree k → ℕ
  | .leaf _ => s + 1
  | .node _ t f => jmv_bsz (jmv_bsz s t) f + 3

theorem jmv_sz_pos {k : ℕ} (T : jmv_DTree k) : 1 ≤ jmv_sz T := by
  cases T with
  | leaf b => simp [jmv_sz]
  | node i t f => simp only [jmv_sz]; omega

theorem jmv_bsz_eq {k : ℕ} (s : ℕ) (T : jmv_DTree k) : jmv_bsz s T = s + jmv_sz T := by
  induction T generalizing s with
  | leaf b => simp [jmv_bsz, jmv_sz]
  | node i t f iht ihf => simp only [jmv_bsz, jmv_sz, iht, ihf]; omega

/-- Depth bound on the compiled size (inductively tight form): `jmv_sz T + 3 ≤ 2^(depth+2)`. -/
theorem jmv_sz_le' {k : ℕ} (T : jmv_DTree k) : jmv_sz T + 3 ≤ 2 ^ (jmv_dtDepth T + 2) := by
  induction T with
  | leaf b => simp [jmv_sz, jmv_dtDepth]
  | node i t f iht ihf =>
    simp only [jmv_sz, jmv_dtDepth]
    have ht : jmv_sz t + 3 ≤ 2 ^ (max (jmv_dtDepth t) (jmv_dtDepth f) + 2) :=
      iht.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hf : jmv_sz f + 3 ≤ 2 ^ (max (jmv_dtDepth t) (jmv_dtDepth f) + 2) :=
      ihf.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    set d := max (jmv_dtDepth t) (jmv_dtDepth f) with hd
    have h2 : 2 ^ (d + 1 + 2) = 2 ^ (d + 2) + 2 ^ (d + 2) := by
      rw [show d + 1 + 2 = (d + 2) + 1 from by omega, pow_succ]; ring
    omega

/-- Depth bound on the compiled size: a depth-`d` tree compiles to at most `2^(d+2)` gates. -/
theorem jmv_sz_le {k : ℕ} (T : jmv_DTree k) : jmv_sz T ≤ 2 ^ (jmv_dtDepth T + 2) := by
  have := jmv_sz_le' T; omega

/-! ## Compiling one decision tree to a `rev_BCirc` fragment -/

/-- The designated output wire of `T` compiled on top of a size-`s` circuit (the last wire). -/
def jmv_outIdx {k : ℕ} (s : ℕ) (T : jmv_DTree k) : Fin (k + jmv_bsz s T) :=
  ⟨k + jmv_bsz s T - 1, by have := jmv_sz_pos T; rw [jmv_bsz_eq]; omega⟩

/-- **The tree compiler.**  `jmv_build T s c` appends gates to `c : rev_BCirc k s`, computing
`jmv_dtEval T` into its last wire.  A leaf is a `const`; a node `if x_i then t else f` is the
multiplexer `f ⊕ (x_i ∧ (t ⊕ f))` (`3` gates on top of the two subtrees). -/
def jmv_build {k : ℕ} : (T : jmv_DTree k) → (s : ℕ) → rev_BCirc k s → rev_BCirc k (jmv_bsz s T)
  | .leaf b, s, c => rev_BCirc.snoc c (rev_BGate.const b)
  | .node i t f, s, c =>
      rev_BCirc.snoc
        (rev_BCirc.snoc
          (rev_BCirc.snoc (jmv_build f (jmv_bsz s t) (jmv_build t s c))
            (rev_BGate.xor
              ⟨k + jmv_bsz s t - 1, by
                have h1 := jmv_bsz_eq s t; have h2 := jmv_bsz_eq (jmv_bsz s t) f
                have := jmv_sz_pos t; have := jmv_sz_pos f; omega⟩
              ⟨k + jmv_bsz (jmv_bsz s t) f - 1, by
                have := jmv_sz_pos f; have := jmv_bsz_eq (jmv_bsz s t) f; omega⟩))
          (rev_BGate.and ⟨i.val, by omega⟩
            ⟨k + jmv_bsz (jmv_bsz s t) f, by omega⟩))
        (rev_BGate.xor
          ⟨k + jmv_bsz (jmv_bsz s t) f - 1, by
            have := jmv_sz_pos f; have := jmv_bsz_eq (jmv_bsz s t) f; omega⟩
          ⟨k + jmv_bsz (jmv_bsz s t) f + 1, by omega⟩)

/-- Reading a preserved (low) wire through one `snoc`. -/
theorem jmv_snoc_lo {k s : ℕ} (c : rev_BCirc k s) (g : rev_BGate (k + s)) (x : Fin k → Bool)
    (p : ℕ) (h : p < k + s) (h' : p < k + (s + 1)) :
    rev_eval (rev_BCirc.snoc c g) x ⟨p, h'⟩ = rev_eval c x ⟨p, h⟩ := by
  rw [rev_eval_snoc]; exact dif_pos h

/-- Reading the fresh (top) wire through one `snoc`. -/
theorem jmv_snoc_hi {k s : ℕ} (c : rev_BCirc k s) (g : rev_BGate (k + s)) (x : Fin k → Bool)
    (h' : k + s < k + (s + 1)) :
    rev_eval (rev_BCirc.snoc c g) x ⟨k + s, h'⟩ = g.apply (rev_eval c x) := by
  rw [rev_eval_snoc]; exact dif_neg (lt_irrefl _)

/-- **Low wires are preserved**: building `T` on top of `c` leaves every pre-existing wire value
unchanged. -/
theorem jmv_build_pres {k : ℕ} (x : Fin k → Bool) :
    ∀ (T : jmv_DTree k) (s : ℕ) (c : rev_BCirc k s) (p : ℕ)
      (hlo : p < k + s) (hhi : p < k + jmv_bsz s T),
      rev_eval (jmv_build T s c) x ⟨p, hhi⟩ = rev_eval c x ⟨p, hlo⟩
  | .leaf b, s, c, p, hlo, hhi => by
      show rev_eval (rev_BCirc.snoc c (rev_BGate.const b)) x ⟨p, hhi⟩ = _
      exact jmv_snoc_lo c _ x p hlo hhi
  | .node i t f, s, c, p, hlo, hhi => by
      have hst : s ≤ jmv_bsz s t := by rw [jmv_bsz_eq]; omega
      have htf : jmv_bsz s t ≤ jmv_bsz (jmv_bsz s t) f := by rw [jmv_bsz_eq (jmv_bsz s t) f]; omega
      have hb : p < k + jmv_bsz (jmv_bsz s t) f := by omega
      show rev_eval (rev_BCirc.snoc (rev_BCirc.snoc (rev_BCirc.snoc
        (jmv_build f (jmv_bsz s t) (jmv_build t s c)) _) _) _) x ⟨p, hhi⟩ = _
      rw [jmv_snoc_lo _ _ x p (by omega) hhi, jmv_snoc_lo _ _ x p (by omega) (by omega),
        jmv_snoc_lo _ _ x p hb (by omega),
        jmv_build_pres x f (jmv_bsz s t) (jmv_build t s c) p (by omega) hb,
        jmv_build_pres x t s c p hlo (by omega)]

/-- Wire reads depend only on the index value. -/
theorem jmv_eval_at {k s : ℕ} (c : rev_BCirc k s) (x : Fin k → Bool) {p q : ℕ}
    (hp : p < k + s) (hq : q < k + s) (h : p = q) :
    rev_eval c x ⟨p, hp⟩ = rev_eval c x ⟨q, hq⟩ := by subst h; rfl

/-- Reading the fresh (top) wire through one `snoc`, with the index given by value. -/
theorem jmv_snoc_hi' {k s : ℕ} (c : rev_BCirc k s) (g : rev_BGate (k + s)) (x : Fin k → Bool)
    (p : ℕ) (hp : p = k + s) (h' : p < k + (s + 1)) :
    rev_eval (rev_BCirc.snoc c g) x ⟨p, h'⟩ = g.apply (rev_eval c x) := by
  subst hp; rw [rev_eval_snoc]; exact dif_neg (lt_irrefl _)

/-- **Output correctness**: the designated (last) wire of `jmv_build T s c` computes `jmv_dtEval T`.
Stated for any wire `w` whose value is that of the last wire. -/
theorem jmv_build_out {k : ℕ} (x : Fin k → Bool) :
    ∀ (T : jmv_DTree k) (s : ℕ) (c : rev_BCirc k s) (w : Fin (k + jmv_bsz s T))
      (hw : (w : ℕ) = k + jmv_bsz s T - 1),
      rev_eval (jmv_build T s c) x w = jmv_dtEval T x
  | .leaf b, s, c, ⟨wv, hwlt⟩, hw => by
      simp only [jmv_bsz] at hw
      show rev_eval (rev_BCirc.snoc c (rev_BGate.const b)) x ⟨wv, hwlt⟩ = _
      rw [rev_eval_snoc, dif_neg (by simp only [Fin.val_mk]; omega)]
      rfl
  | .node i t f, s, c, ⟨wv, hwlt⟩, hw => by
      have hpt := jmv_sz_pos t
      have hpf := jmv_sz_pos f
      have hae := jmv_bsz_eq s t
      have hbe := jmv_bsz_eq (jmv_bsz s t) f
      simp only [jmv_bsz] at hw
      -- subtree output values inside `cF = jmv_build f (jmv_bsz s t) (jmv_build t s c)`
      have hT : rev_eval (jmv_build f (jmv_bsz s t) (jmv_build t s c)) x
                  ⟨k + jmv_bsz s t - 1, by omega⟩ = jmv_dtEval t x := by
        rw [jmv_build_pres x f (jmv_bsz s t) (jmv_build t s c) (k + jmv_bsz s t - 1)
              (by omega) (by omega)]
        exact jmv_build_out x t s c ⟨k + jmv_bsz s t - 1, by omega⟩ rfl
      have hF : rev_eval (jmv_build f (jmv_bsz s t) (jmv_build t s c)) x
                  ⟨k + jmv_bsz (jmv_bsz s t) f - 1, by omega⟩ = jmv_dtEval f x :=
        jmv_build_out x f (jmv_bsz s t) (jmv_build t s c)
          ⟨k + jmv_bsz (jmv_bsz s t) f - 1, by omega⟩ rfl
      show rev_eval (rev_BCirc.snoc (rev_BCirc.snoc (rev_BCirc.snoc
        (jmv_build f (jmv_bsz s t) (jmv_build t s c)) _) _) _) x ⟨wv, hwlt⟩ = _
      -- peel g3 (top wire), then expose its xor
      rw [rev_eval_snoc, dif_neg (by simp only [Fin.val_mk]; omega)]
      simp only [rev_BGate.apply]
      -- g3 inputs: wire (k+b-1) = f-output, wire (k+b+1) = g2-output
      rw [jmv_snoc_lo _ _ x (k + jmv_bsz (jmv_bsz s t) f - 1) (by omega) (by omega),
        jmv_snoc_lo _ _ x (k + jmv_bsz (jmv_bsz s t) f - 1) (by omega) (by omega), hF,
        rev_eval_snoc, dif_neg (by simp only [Fin.val_mk]; omega)]
      simp only [rev_BGate.apply]
      -- g2 inputs: query wire i, and wire (k+b) = g1-output
      rw [jmv_snoc_lo _ _ x i.val (by omega) (by omega),
        rev_eval_input _ x ⟨i.val, by omega⟩ (by simp only [Fin.val_mk]; omega),
        rev_eval_snoc, dif_neg (by simp only [Fin.val_mk]; omega)]
      simp only [rev_BGate.apply]
      -- g1 inputs: wire (k+a-1) = t-output, wire (k+b-1) = f-output
      rw [hT, hF]
      -- finish: Boolean multiplexer identity  f ⊕ (x_i ∧ (t ⊕ f)) = if x_i then t else f
      simp only [jmv_dtEval, Fin.eta]
      cases x i <;> cases jmv_dtEval t x <;> cases jmv_dtEval f x <;> rfl

/-! ## Family compiler: compile `o` decision trees into one circuit -/

/-- Resulting size of building a whole list of trees on top of a size-`s` circuit. -/
def jmv_bszL {k : ℕ} (s : ℕ) : List (jmv_DTree k) → ℕ
  | [] => s
  | T :: ts => jmv_bszL (jmv_bsz s T) ts

/-- Build a whole list of trees, left to right, on top of `c`. -/
def jmv_buildL {k : ℕ} : (ts : List (jmv_DTree k)) → (s : ℕ) → rev_BCirc k s →
    rev_BCirc k (jmv_bszL s ts)
  | [], s, c => c
  | T :: ts, s, c => jmv_buildL ts (jmv_bsz s T) (jmv_build T s c)

theorem jmv_bszL_ge {k : ℕ} : ∀ (s : ℕ) (ts : List (jmv_DTree k)), s ≤ jmv_bszL s ts
  | s, [] => le_refl s
  | s, T :: ts => by
      have := jmv_bszL_ge (jmv_bsz s T) ts; have := jmv_bsz_eq s T
      show s ≤ jmv_bszL (jmv_bsz s T) ts; omega

theorem jmv_bszL_eq {k : ℕ} : ∀ (s : ℕ) (ts : List (jmv_DTree k)),
    jmv_bszL s ts = s + (ts.map jmv_sz).sum
  | s, [] => by simp [jmv_bszL]
  | s, T :: ts => by
      show jmv_bszL (jmv_bsz s T) ts = _
      rw [jmv_bszL_eq (jmv_bsz s T) ts, jmv_bsz_eq s T]; simp [List.map_cons]; ring

/-- Low wires preserved under building a whole list. -/
theorem jmv_buildL_pres {k : ℕ} (x : Fin k → Bool) :
    ∀ (ts : List (jmv_DTree k)) (s : ℕ) (c : rev_BCirc k s) (p : ℕ)
      (hlo : p < k + s) (hhi : p < k + jmv_bszL s ts),
      rev_eval (jmv_buildL ts s c) x ⟨p, hhi⟩ = rev_eval c x ⟨p, hlo⟩
  | [], s, c, p, hlo, hhi => rfl
  | T :: ts, s, c, p, hlo, hhi => by
      have hb : p < k + jmv_bsz s T := by have := jmv_bsz_eq s T; omega
      show rev_eval (jmv_buildL ts (jmv_bsz s T) (jmv_build T s c)) x ⟨p, hhi⟩ = _
      rw [jmv_buildL_pres x ts (jmv_bsz s T) (jmv_build T s c) p hb hhi,
        jmv_build_pres x T s c p hlo hb]

/-- The output wire (value index) of the `r`-th tree built from the list. -/
def jmv_posL {k : ℕ} : (ts : List (jmv_DTree k)) → (s : ℕ) → Fin ts.length → ℕ
  | [], _, r => r.elim0
  | T :: ts, s, ⟨0, _⟩ => k + jmv_bsz s T - 1
  | T :: ts, s, ⟨r' + 1, h⟩ =>
      jmv_posL ts (jmv_bsz s T) ⟨r', by simp only [List.length_cons] at h; omega⟩

theorem jmv_posL_lt {k : ℕ} :
    ∀ (ts : List (jmv_DTree k)) (s : ℕ) (r : Fin ts.length), jmv_posL ts s r < k + jmv_bszL s ts
  | [], s, r => r.elim0
  | T :: ts, s, ⟨0, hr⟩ => by
      show k + jmv_bsz s T - 1 < k + jmv_bszL (jmv_bsz s T) ts
      have := jmv_sz_pos T; have := jmv_bsz_eq s T; have := jmv_bszL_ge (jmv_bsz s T) ts; omega
  | T :: ts, s, ⟨r' + 1, hr⟩ => by
      show jmv_posL ts (jmv_bsz s T) _ < k + jmv_bszL (jmv_bsz s T) ts
      exact jmv_posL_lt ts (jmv_bsz s T) _

/-- **Family output correctness**: the `r`-th tree's output wire computes `jmv_dtEval (ts.get r)`. -/
theorem jmv_posL_spec {k : ℕ} (x : Fin k → Bool) :
    ∀ (ts : List (jmv_DTree k)) (s : ℕ) (c : rev_BCirc k s) (r : Fin ts.length)
      (hb : jmv_posL ts s r < k + jmv_bszL s ts),
      rev_eval (jmv_buildL ts s c) x ⟨jmv_posL ts s r, hb⟩ = jmv_dtEval (ts.get r) x
  | [], s, c, r, hb => r.elim0
  | T :: ts, s, c, ⟨0, hr⟩, hb => by
      have hlo : k + jmv_bsz s T - 1 < k + jmv_bsz s T := by
        have := jmv_sz_pos T; have := jmv_bsz_eq s T; omega
      show rev_eval (jmv_buildL ts (jmv_bsz s T) (jmv_build T s c)) x ⟨k + jmv_bsz s T - 1, hb⟩ = _
      rw [jmv_buildL_pres x ts (jmv_bsz s T) (jmv_build T s c) (k + jmv_bsz s T - 1) hlo hb,
        jmv_build_out x T s c ⟨k + jmv_bsz s T - 1, hlo⟩ rfl]
      rfl
  | T :: ts, s, c, ⟨r' + 1, hr⟩, hb => by
      show rev_eval (jmv_buildL ts (jmv_bsz s T) (jmv_build T s c)) x
        ⟨jmv_posL ts (jmv_bsz s T) _, hb⟩ = _
      exact jmv_posL_spec x ts (jmv_bsz s T) (jmv_build T s c) _ hb

/-- The compiled circuit of a family `D : Fin o → DTree k`. -/
def jmv_famCirc {k o : ℕ} (D : Fin o → jmv_DTree k) : rev_BCirc k (jmv_bszL 0 (List.ofFn D)) :=
  jmv_buildL (List.ofFn D) 0 rev_BCirc.nil

/-- The gate count of the compiled family. -/
def jmv_famSize {k o : ℕ} (D : Fin o → jmv_DTree k) : ℕ := jmv_bszL 0 (List.ofFn D)

/-- The output wire of family-member `r`. -/
def jmv_famWire {k o : ℕ} (D : Fin o → jmv_DTree k) (r : Fin o) : Fin (k + jmv_famSize D) :=
  ⟨jmv_posL (List.ofFn D) 0 ⟨r.val, by rw [List.length_ofFn]; exact r.isLt⟩,
    jmv_posL_lt (List.ofFn D) 0 ⟨r.val, by rw [List.length_ofFn]; exact r.isLt⟩⟩

/-- **Family wire correctness**: on input `x`, the wire `jmv_famWire D r` carries `jmv_dtEval (D r)`. -/
theorem jmv_famWire_spec {k o : ℕ} (D : Fin o → jmv_DTree k) (x : Fin k → Bool) (r : Fin o) :
    rev_eval (jmv_famCirc D) x (jmv_famWire D r) = jmv_dtEval (D r) x := by
  have hb := jmv_posL_lt (List.ofFn D) 0 ⟨r.val, by rw [List.length_ofFn]; exact r.isLt⟩
  simp only [jmv_famCirc, jmv_famWire, jmv_famSize]
  rw [jmv_posL_spec x (List.ofFn D) 0 rev_BCirc.nil
        ⟨r.val, by rw [List.length_ofFn]; exact r.isLt⟩ hb,
    List.get_ofFn]
  exact congrArg (fun T => jmv_dtEval T x) (congrArg D (Fin.ext rfl))

/-- Gate-count bound: if every tree of the family has depth `≤ d`, the circuit has
`≤ o · 2^(d+2)` gates. -/
theorem jmv_famSize_le {k o d : ℕ} (D : Fin o → jmv_DTree k)
    (hd : ∀ r, jmv_dtDepth (D r) ≤ d) : jmv_famSize D ≤ o * 2 ^ (d + 2) := by
  rw [jmv_famSize, jmv_bszL_eq]
  have hbound : ∀ y ∈ (List.ofFn D).map jmv_sz, y ≤ 2 ^ (d + 2) := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨T, hT, rfl⟩ := hy
    rw [List.mem_ofFn] at hT
    obtain ⟨r, rfl⟩ := hT
    exact (jmv_sz_le (D r)).trans (Nat.pow_le_pow_right (by norm_num) (by have := hd r; omega))
  have hsum := List.sum_le_length_nsmul ((List.ofFn D).map jmv_sz) (2 ^ (d + 2)) hbound
  rw [List.length_map, List.length_ofFn, smul_eq_mul] at hsum
  omega

/-! ## Imported-hypothesis statement (JMV local reduction) and the capstone

The ONLY hypothesis that remains open in the quantum row-C circuit layer is `JMVData`, which is
exactly the content of the imported local-reduction theorem of circuit-note (`\cref{imp:jmv}`,
Jansen–Melkebeek–Volkovich Thm 1 + the remark after it): a polynomial-time map sending the input to
a family of depth-`O(1)` decision trees over `u = n + O(log n)` clause-index bits, computing the
three variables and three signs of each clause of the 3-CNF `φ_x`.  **JMV itself is imported, not
reproved**; `JMVData` packages its output in a form this module can compile. -/

/-- **The imported JMV local reduction, as data.**  For a clause index of `u` bits, a family of `o`
decision trees over the index bits (each of depth `≤ d`), and a decoding saying which output tree
computes the `i`-th bit of the `t`-th variable (`pvar`) resp. the `t`-th sign (`psgn`).  The
asymptotic content of `\cref{imp:jmv}` is: `d = O(1)` and `o = 3v+3 = O(n)` (so the circuit size
`g ≤ o·2^(d+2) = O(n)`); here `d`, `o` are explicit fields, and the `O(n)` size is the conclusion
`jmv_famSize_le`. -/
structure JMVData (u v o d : ℕ) where
  /-- The `o` decision trees (each output bit of `E_x`). -/
  D : Fin o → jmv_DTree u
  /-- Which tree computes bit `i` of variable `t` of the clause. -/
  pvar : Fin 3 → Fin v → Fin o
  /-- Which tree computes sign `t` of the clause. -/
  psgn : Fin 3 → Fin o
  /-- Every tree has depth `≤ d` (JMV: `d = O(1)`). -/
  depth_le : ∀ r, jmv_dtDepth (D r) ≤ d

namespace JMVData

variable {u v o d : ℕ} (J : JMVData u v o d)

/-- The variables of each clause read off the reduction. -/
def var (j : Basis u) : Fin 3 → Basis v := fun t i => jmv_dtEval (J.D (J.pvar t i)) j
/-- The signs of each clause read off the reduction. -/
def sgn (j : Basis u) : Fin 3 → Bool := fun t => jmv_dtEval (J.D (J.psgn t)) j
/-- The compiled classical encoder circuit `c`. -/
def circ : rev_BCirc u (jmv_famSize J.D) := jmv_famCirc J.D
/-- Variable-wire positions. -/
def pos : Fin 3 → Fin v → Fin (u + jmv_famSize J.D) := fun t i => jmv_famWire J.D (J.pvar t i)
/-- Sign-wire positions. -/
def spos : Fin 3 → Fin (u + jmv_famSize J.D) := fun t => jmv_famWire J.D (J.psgn t)

theorem hpos (j : Basis u) (t : Fin 3) (i : Fin v) :
    rev_eval J.circ j (J.pos t i) = J.var j t i :=
  jmv_famWire_spec J.D j (J.pvar t i)

theorem hspos (j : Basis u) (t : Fin 3) :
    rev_eval J.circ j (J.spos t) = J.sgn j t :=
  jmv_famWire_spec J.D j (J.psgn t)

theorem size_le : jmv_famSize J.D ≤ o * 2 ^ (d + 2) := jmv_famSize_le J.D J.depth_le

end JMVData

/-! ## The capstone: the last detector hypothesis is exactly `JMVData` -/

/-- **`Σ_j p_D(j)` is one amplitude, from `JMVData` alone.**  The encoder circuit `c`, positions
`pos`/`spos` and the hypotheses `hpos`/`hspos` of `rowC_sum_eq_amplitude` are produced by compiling
the imported JMV decision-tree family; nothing else is assumed. -/
theorem rowC_fromJMV {u v o d w : ℕ} (J : JMVData u v o d) (W : List (Gate (v + w)))
    (oq : Fin (v + w)) :
    ((∑ j : Basis u, det_pD W oq J.var J.sgn j : ℝ) : ℂ) =
      (2 : ℂ) ^ u * amplitude
        (dc_bigCircuit (rev_dcEnc w J.circ J.pos J.spos) W oq)
        (eprIn u (dc_m (jmv_famSize J.D) v w) (dc_sIn (jmv_famSize J.D) v w))
        (eprIn u (dc_m (jmv_famSize J.D) v w) (dc_tOut (jmv_famSize J.D) v w)) :=
  rowC_sum_eq_amplitude J.circ W oq J.var J.sgn J.pos J.spos J.hpos J.hspos

/-- **Soundness from `JMVData` alone** (arbitrary guessed circuit `W`): if the single amplitude
vanishes, the read-off assignment satisfies every clause. -/
theorem rowC_fromJMV_soundness {u v o d w : ℕ} (J : JMVData u v o d) (W : List (Gate (v + w)))
    (oq : Fin (v + w))
    (h0 : amplitude (dc_bigCircuit (rev_dcEnc w J.circ J.pos J.spos) W oq)
        (eprIn u (dc_m (jmv_famSize J.D) v w) (dc_sIn (jmv_famSize J.D) v w))
        (eprIn u (dc_m (jmv_famSize J.D) v w) (dc_tOut (jmv_famSize J.D) v w)) = 0) :
    ∀ j, det_sat J.var J.sgn (det_assign W oq) j :=
  rowC_soundness J.circ W oq J.var J.sgn J.pos J.spos J.hpos J.hspos h0

/-- **Explicit two-qubit-gate count of the big circuit built from `JMVData`.**  Writing
`g = jmv_famSize J.D ≤ o·2^(d+2)`, combining `rev_dc_counts` (encoder: `≤ 6g + 3(v+w) + 3`
two-qubit gates) with `dc_twoCount_bigCircuit` (`≤ 9·twoCount W + 3·twoCount Enc + 2u + 46`) gives
`≤ 9·twoCount W + 18·g + 9(v+w) + 2u + 55`, hence the fully explicit bound below with
`g ≤ o·2^(d+2)`. -/
theorem rowC_fromJMV_twoCount {u v o d w : ℕ} (J : JMVData u v o d) (W : List (Gate (v + w)))
    (oq : Fin (v + w)) :
    twoCount (dc_bigCircuit (rev_dcEnc w J.circ J.pos J.spos) W oq) ≤
      9 * twoCount W + 18 * (o * 2 ^ (d + 2)) + (9 * (v + w) + 2 * u + 55) := by
  have hbig := dc_twoCount_bigCircuit (rev_dcEnc w J.circ J.pos J.spos) W oq
  have henc := (rev_dc_counts (w := w) J.circ J.pos J.spos).1
  have hg := J.size_le
  -- `twoCount Enc ≤ 6*g + (v+w+(v+w)+(v+w)+3)`; `g ≤ o*2^(d+2)`
  omega

end EthFollowup.Quantum
