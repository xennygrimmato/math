# Theorem A (the geometric barrier) in Lean: placement, cap, and the one hypothesis left

29 Nov 2026. Sources: `q1-notes.md` §§1–2, `review-q1.md` §§1–2, `paper-barriers/main.tex` §2.3, §3, §4
(`prop:generic`, `thm:cap2`, `cor:cap`, `thm:A`).

Files, all in `research/ports/lean/PortsLean/` and imported from `PortsLean.lean` (namespace `PortsLean.FiltA`):

| file | lines | layer | content |
|---|---|---|---|
| `FiltArith.lean` | 199 | L1 | savings `sGen`, `sOne`, `sZero`, their limits; `valA`; comparison with the cap |
| `FiltSpace.lean` | 305 | L3a | filtrations, `F^{f,x}`, Lemma 1.1(b), the distance `filtDist`, apartments are Euclidean |
| `FiltDist.lean` | 500 | L3b | subspaces and legs as intrinsic filtrations; all distances of the placement |
| `FiltNet.lean` | 354 | L2 | `V = K² ⊕ K^m`, planes `W_a`, hubs, incidences, counts over a finite field |
| `FiltPlacement.lean` | 646 | L4 | placements and their value; the placement of Theorem A; its value |
| `FiltCap.lean` | 462 | cap | Theorem 3.2 (two-merge cap) and Cor. 3.4 (cap on `p`-nets), from (CN) |
| `FiltTheoremA.lean` | 397 | L4 | Theorem A assembled; sets of generic edges; satisfiability of the hypotheses |
| `FiltAxioms.lean` | 69 | check | `#print axioms` for 52 theorems |

Lean v4.36.0, Mathlib as pinned in the project. `lake build`: completed successfully, 18306 jobs (Mathlib not
rebuilt). The seven `Filt*.lean` files compile with no errors and no warnings. There is no `sorry`, no `axiom` and
no `native_decide` (and no `decide`). `lake env lean PortsLean/FiltAxioms.lean` prints 52 lines, every one of them
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

**Git.** `.git/info/exclude` line 10 ignores `research/ports/lean/` in this checkout, so the eight new files do not
show in `git status` (only the edit to `PortsLean.lean` does). Committing them needs `git add -f`. Nothing was
committed or pushed.

## 1. Result in one paragraph

The **placement side** of Theorem A is proved with no hypothesis: the filtrations of `F_q² ⊕ F_q^m`, the function
`filtDist` on pairs of filtrations (well defined, Euclidean in every apartment), the configuration (hubs
`⟨(x,y)⟩`, planes `W_a`, the legs of generic and of rank-one edges), the whole distance table, the counts, and
hence the value: it tends to exactly `(g−q)/(√2(g+1)) + 1/(g+1)` as `T → ∞` and is strictly smaller at every finite
`T`. The **cap side** is proved in every pseudometric space with a (CN) interpolation map: Theorem 3.2 for a
balanced pair of merges and Cor. 3.4 for the net, value `≤ √(g/(2(g+1)))`. (Before this work only the bimedian
inequality was in Lean; `thm:cap2` and `cor:cap` were not.) What links the two sides is **one named hypothesis**,
`FiltModel`: a (CN) pseudometric space in which every apartment of the filtration space is Euclidean. This is
Fact 1.2 of the notes (Cone(spherical building) × ℝ is CAT(0)); it is not formalised.

No step of the paper's proof failed. Section 6 lists the places where the formal statement is not literally the
paper's, and three small points the formalisation made visible.

## 2. Final statements (verbatim)

```lean
-- the hypothesis (Fact 1.2 / `fact:cat`), FiltTheoremA.lean
structure FiltModel.{w} (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  Y : Type w
  [metric : PseudoMetricSpace Y]
  pt : (ℝ → Submodule K V) → Y
  apartment : ∀ F G r, IsDistOf F G r → dist (pt F) (pt G) = r
  γ : ℝ → Y → Y → Y
  cn : IsCNInterp γ

theorem theoremA (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P)
    (M : FiltModel K (Vsp K m)) :
    (∀ ε : ℝ, 0 < ε → ∃ pl : Placement (Node K m) P (Fin m → K) M.Y,
        valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε < value dist (netConfig S) pl)
    ∧ (∀ pl : Placement (Node K m) P (Fin m → K) M.Y,
        value dist (netConfig S) pl
          ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))))
    ∧ valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
        = 1 / √2 - (((Fintype.card K : ℝ) + 1) / √2 - 1) / ((Fintype.card K : ℝ) ^ m + 1)
    ∧ valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
        < √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1)))
    ∧ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1))) < 1 / √2

theorem theoremA_iSup (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P)
    (M : FiltModel K (Vsp K m)) :
    valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
        ≤ ⨆ pl : Placement (Node K m) P (Fin m → K) M.Y, value dist (netConfig S) pl
    ∧ ⨆ pl : Placement (Node K m) P (Fin m → K) M.Y, value dist (netConfig S) pl
        ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1)))
```

Context: `{K : Type*} [Field K] [Fintype K] {m : ℕ} {P : Type*} [Fintype P]`; `valA q g = (g − q)/(√2 (g+1)) +
1/(g+1)`. The two halves, each without `FiltModel`:

```lean
-- lower bound: needs only that d realises the apartments; true for d = filtDist, pt = id
theorem theoremA_lower (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P) {Y : Type*}
    {d : Y → Y → ℝ} {pt : (ℝ → Submodule K (Vsp K m)) → Y} (hd : Realizes d pt) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ pl : Placement (Node K m) P (Fin m → K) Y,
      valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε < value d (netConfig S) pl

theorem theoremA_lower_filtDist (hm : 2 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ pl : Placement (Node K m) P (Fin m → K) (ℝ → Submodule K (Vsp K m)),
      valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε < value filtDist (netConfig S) pl

-- upper bound: every pseudometric space with a (CN) interpolation map
theorem theoremA_upper (hm : 1 ≤ m) (hp : 2 ≤ Fintype.card P) (S : Slopes K P) {X : Type*}
    [PseudoMetricSpace X] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ)
    (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (netConfig S) pl
      ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1)))
```

The explicit placement (`σ` a fixed-point-free permutation of `P`, the "cyclic order"; `k₀` a default class;
`Realizes d pt` as above), `FiltPlacement.lean`:

```lean
theorem ratio_placementA (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 1 ≤ m) {T : ℝ}
    (hT : 0 < T) (k : P) :
    bval d (netConfig S) ((placementA S σ k₀ T).map pt) k / numEdges (netConfig (m := m) S)
      = (nGen K m * sGen T + nOne S σ k₀ m k * sOne T + nZero S σ k₀ m k * sZero T)
        / (√2 * (((Fintype.card K : ℝ) ^ m) ^ 2 - 1))

theorem theoremA_placement [Finite P] (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m) - ε
      < value d (netConfig S) ((placementA S σ k₀ T).map pt)

theorem tendsto_value_placementA [Finite P] (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k)
    (hm : 2 ≤ m) :
    Tendsto (fun T => value d (netConfig S) ((placementA S σ k₀ T).map pt)) atTop
      (𝓝 (valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)))

theorem value_placementA_lt [Finite P] (hd : Realizes d pt) (hσ : ∀ k, σ k ≠ k) (hm : 2 ≤ m)
    {T : ℝ} (hT : 0 < T) :
    value d (netConfig S) ((placementA S σ k₀ T).map pt)
      < valA (Fintype.card K) ((Fintype.card K : ℝ) ^ m)
```

The cap, `FiltCap.lean` (`{N P G X : Type*} [PseudoMetricSpace X]`):

```lean
def BalancedPair (c : Config N P G) (k l : P) : Prop :=
  ∀ g g' : G, (c.E.filter fun e => c.cls k e.1 = g ∧ c.cls l e.2 = g').card
    = (c.E.filter fun e => c.cls k e.1 = g ∧ c.cls l e.1 = g').card

theorem cap_two [Fintype G] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ) (c : Config N P G)
    (hs : c.Symm) (pl : Placement N P G X) {k l : P} (hb : BalancedPair c k l)
    (hδk : 0 < delta dist pl k) (hδl : 0 < delta dist pl l) :
    bval dist c pl k + bval dist c pl l
      ≤ √(numEdges c * (crossEdges c k + crossEdges c l))

theorem net_balanced {k l : P} (hkl : k ≠ l) : BalancedPair (netConfig (m := m) S) k l

theorem cap_net [Finite P] {γ : ℝ → X → X → X} (hγ : IsCNInterp γ) {k l : P} (hkl : k ≠ l)
    (hm : 1 ≤ m) (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (netConfig S) pl
      ≤ √((Fintype.card K : ℝ) ^ m / (2 * ((Fintype.card K : ℝ) ^ m + 1)))
```

Sets of generic edges ("on every balanced set `C` of generic edges `F_CAT(C) = 1/√2`"), `FiltTheoremA.lean`:

```lean
theorem value_generic [Finite P] (hd : Realizes d pt) (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    {C : Finset (Node K m × Node K m)} (hC : ∀ e ∈ C, Generic (e.1 - e.2))
    (hs : (genConfig S C).Symm) (hne : C.Nonempty) :
    value d (genConfig S C) ((placementA S σ k₀ T).map pt) = sGen T / √2
-- tendsto_value_generic : … → 1/√2 ;  value_generic_lt : … < 1/√2 for every T > 0

theorem cap_generic [Finite P] {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X → X → X}
    (hγ : IsCNInterp γ) {C : Finset (Node K m × Node K m)} (hC : ∀ e ∈ C, Generic (e.1 - e.2))
    (hs : (genConfig S C).Symm) {k l : P} (hb : BalancedPair (genConfig S C) k l)
    (pl : Placement (Node K m) P (Fin m → K) X) :
    value dist (genConfig S C) pl ≤ 1 / √2

-- the set of ALL generic edges (X_q(P) for m = 2) is balanced; hence the cap 1/√2 for it
theorem genAll_balanced {k l : P} (hkl : k ≠ l) : BalancedPair (genConfig S (genAll K m)) k l
theorem cap_genAll … (hkl : k ≠ l) (pl) : value dist (genConfig S (genAll K m)) pl ≤ 1 / √2
```

Satisfiability: `stdSlopes K : Slopes K (Fin 3)` (representatives `(1,0), (0,1), (1,1)`, any field);
`exists_perm_ne` (a fixed-point-free permutation exists when `|P| ≥ 2`); `realizes_filtDist : Realizes filtDist id`;
`isCNInterp_inner` (existing) for the cap. `theoremA_F2` is `theoremA` for `K = ZMod 2`, `P = Fin 3`:
`valA 2 (2^m) − ε < value … ≤ √(2^m/(2(2^m+1)))`.

## 3. The layers

### L1 (`FiltArith.lean`): arithmetic. All proved.

```lean
noncomputable def sGen (T : ℝ) : ℝ := 2 * T + 1 - 2 * √(T ^ 2 + 1 / 2)      -- generic edge
noncomputable def sOne (T : ℝ) : ℝ := 2 * T - 2 * √(T ^ 2 - √2 * T + 1)     -- rank one, assigned class
noncomputable def sZero (T : ℝ) : ℝ := 2 * T - 2 * √(T ^ 2 + 1)             -- rank one, other classes
noncomputable def valA (q g : ℝ) : ℝ := (g - q) / (√2 * (g + 1)) + 1 / (g + 1)
```

`sGen_lt_one`, `sGen_ge` (`1 − 1/(2T) ≤ sGen T < 1`, the rate of Prop. 2.1), `sOne_eq`
(`sOne T = sGen (T − √2/2) + √2 − 1`), `sOne_lt`, `sZero_neg`, `sZero_ge`; `tendsto_sGen` (→ 1), `tendsto_sOne`
(→ √2), `tendsto_sZero` (→ 0); `valA_eq` (`= 1/√2 − ((q+1)/√2 − 1)/(g+1)`), `valA_lt` (`< 1/√2`, `q ≥ 1`),
`valA_lt_cap` (`< √(g/(2(g+1)))`, `q ≥ 2`, `g > 0`), `tendsto_valA` and `tendsto_valA_pow`
(`valA q (q^m) → 1/√2` as `m → ∞`, `q ≥ 2`), `valA_le_limit`, `valA_eq_limit` (the limit of `b_k/E` from the counts).

### L2 (`FiltNet.lean`): the net over a finite field. All proved.

`Node K m = Matrix (Fin m) (Fin 2) K`, `Vsp K m = (Fin 2 → K) × (Fin m → K)`,
`nodePlane a = a.mulVecLin.graph` (the plane `W_a`), `Generic b := Function.Injective b.mulVec`
(`generic_iff_rank : Generic b ↔ b.rank = 2`), `Slopes K P` (pairwise independent `x k ∈ K²`).

- Incidences: `hubVec_mem` (`(z, a z) ∈ W_a`), `collinear_iff` (`a x = a' x ↔` the two hubs coincide),
  `hub_notMem_same`, `hub_notMem_diff` (all hubs are distinct points), `finrank_nodePlane` (= 2),
  `nodePlane_disjoint` (generic ⇒ `W_a ∩ W_{a'} = 0`).
- Rank one: `rk1_disjoint`, `rk1_disjoint_inter` (`h`, `h'`, `W ∩ W'` independent), `rk1_plane_le`
  (`W_a ≤ h ⊕ (W_a ∩ W_{a'})`).
- Counts (`q = |K|`, `g = q^m`): `card_node` (`g²`), `card_generic` (`(g−1)(g−q)`, from Mathlib's
  `card_linearIndependent`), `card_rank_one` (`(g−1)(q+1)`), `card_ker_slope` (`g` matrices with `b x = 0`),
  `card_line` (lines have `g` nodes), `existsUnique_meet` (two lines of different classes meet in one node),
  `evalBij` (`b ↦ (b x, b x')` is a bijection).

The counts of `eq:counts` enter the theorem as: `E = g²(g²−1)/2` (`numEdges_netConfig`), generic partners
`(g−1)(g−q)` per node, `g−1` collinear partners per node and class. `E_other` is not stated separately.

### L3 (`FiltSpace.lean`, `FiltDist.lean`): the metric model. Proved for every field `K`.

```lean
noncomputable def stdFilt {ι : Type*} (f : Basis ι K V) (x : ι → ℝ) (s : ℝ) : Submodule K V :=
  span K (f '' {i | s ≤ x i})                              -- F^{f,x}_s
def IsDistOf (F G : ℝ → Submodule K V) (r : ℝ) : Prop :=   -- a common apartment, distance r in it
  ∃ (n : ℕ) (f : Basis (Fin n) K V) (x x' : Fin n → ℝ),
    F = stdFilt f x ∧ G = stdFilt f x' ∧ r = √(∑ i, (x i - x' i) ^ 2)
noncomputable def filtDist (F G : ℝ → Submodule K V) : ℝ :=
  if h : ∃ r, IsDistOf F G r then h.choose else 0
```

- `isFiltration_stdFilt`: `F^{f,x}` is decreasing, left-continuous, `⊤` to the left, `⊥` to the right.
- `finrank_stdFilt_inf` (**Lemma 1.1(b)**): `dim(F_s ∩ F'_{s'}) = #{i | s ≤ x i ∧ s' ≤ x' i}`.
- `multiset_eq_of_quad`: a finite multiset of points of `ℝ²` is determined by its quadrant counts.
- `sum_eq_of_stdFilt_eq`, `IsDistOf.unique`: **the distance is well defined** (two bases adapted to the same pair
  give the same multiset of level pairs).
- `filtDist_stdFilt`: `filtDist (F^{f,x}) (F^{f,x'}) = √(∑ (x i − x' i)²)` for **every** basis `f`.
  Also `filtDist_comm`, `filtDist_nonneg`.

So "apartments embed isometrically" did not have to be assumed for the placement: `filtDist` is a function for
which it is a theorem. The intrinsic points:

```lean
noncomputable def subFilt (U : Submodule K V) (s : ℝ) : Submodule K V :=   -- U at level 1, V at level 0
  if s ≤ 0 then ⊤ else if s ≤ 1 then U else ⊥
noncomputable def leg3 (A B : Submodule K V) (α β s : ℝ) : Submodule K V := -- A at α, B at 0, V at −β
  if s ≤ -β then ⊤ else if s ≤ 0 then B else if s ≤ α then A else ⊥
noncomputable def legGen (W W' : Submodule K V) (T : ℝ) : ℝ → Submodule K V :=
  leg3 W (W ⊔ someCompl (W ⊔ W')) ((1 + T) / 2) (T / 2)
noncomputable def legOne (h h' I : Submodule K V) (T : ℝ) : ℝ → Submodule K V :=
  leg3 h (h ⊔ complThrough (h ⊔ h') I) (T / √2) (T / √2)
```

`legGen` is the paper's `x_e` ("`W` at `(1+T)/2`, `W ⊕ R` at `0`, `V` at `−T/2`"); `legOne` is `F^{f,Tu}` for
`f = (h, i, r, h')`, `u = (1,0,…,0,−1)/√2`, written without the basis. Distances (each by exhibiting one basis
adapted to both points, built from four independent blocks, `exists_basis4`):

| Lean | statement | paper |
|---|---|---|
| `filtDist_subFilt` | `d(U,U')² = dim(U+U') − dim(U∩U')` | notes §1 |
| `dist_point_point` | distinct points: `√2` | "all hub distances are √2" |
| `isDistOf_leg_leg` | `V = A ⊕ R ⊕ B`: `d² = (dim A + dim B)(α+β)²` | |
| `isDistOf_leg_point` | point `h ⊂ A`: `d² = (α−1)² + (dim A − 1)α² + dim B·β²` | |
| `isDistOf_leg_point_off` | point `p ⊂ A ⊕ R`, `p ⊄ A`: `d² = dim A·α² + 1 + dim B·β²` | |
| `isDistOf_legGen` | `d(x_e, y_e) = 2T + 1` | Prop. 2.1 |
| `isDistOf_legGen_point` | `d(x_e, h) = √(T² + ½)` for every point `h ⊂ W` | Prop. 2.1 |
| `isDistOf_legOne` | rank one: `d(x, y) = 2T` | |
| `isDistOf_legOne_point` | rank one, assigned hub: `√(T² − √2 T + 1)` | Lemma 1.4, exact |
| `isDistOf_legOne_point_off` | rank one, other points of `W`: `√(T² + 1)` | Lemma 1.4, exact |
| `prop_2_1` | Prop. 2.1 for the net, with `filtDist` | `prop:generic` |

`isFiltration_leg3`, `isFiltration_subFilt`: the points of the placement are filtrations.

### L4 (`FiltPlacement.lean`): the placement and its value. Proved.

`Config N P G` (edges as a finset of ordered pairs, `cls k n` the group of `n` in merge `k`), `Placement N P G X`
(`leg (n, n')` = the leg at `n` of the edge `{n, n'}`; `hub k G`), and for a distance function `d`:

```lean
def saving (k : P) (e : N × N) : ℝ :=
  d (pl.leg e) (pl.leg e.swap) - d (pl.leg e) (pl.hub k (c.cls k e.1))
    - d (pl.leg e.swap) (pl.hub k (c.cls k e.2))
noncomputable def Lsum : ℝ := (∑ e ∈ c.E, d (pl.leg e) (pl.leg e.swap)) / 2
noncomputable def Hsum (k : P) : ℝ := ∑ e ∈ c.E, d (pl.leg e) (pl.hub k (c.cls k e.1))
noncomputable def delta (k : P) : ℝ := ⨆ p : G × G, d (pl.hub k p.1) (pl.hub k p.2)
noncomputable def bval (k : P) : ℝ := (Lsum d c pl - Hsum d c pl k) / delta d pl k
noncomputable def numEdges : ℝ := (c.E.card : ℝ) / 2
noncomputable def value : ℝ := ⨅ k, bval d c pl k / numEdges c
```

`L_sub_H`: `L − H_k = (Σ_{ordered e} s^k_e)/2` for a symmetric edge set (the paper's `b_k δ_k = Σ_e s^k_e`).
`netConfig S`: all ordered pairs of distinct nodes, `cls k a = a x_k`. `placementA S σ k₀ T`: hubs
`subFilt ⟨(x_k, y)⟩`; leg of `(a, a')` = `legGen W_a W_{a'} T` if `a − a'` is generic, else
`legOne h h' (W_a ∩ W_{a'}) T` with `h = ⟨(x_{k₁}, a x_{k₁})⟩`, `h' = ⟨(x_{k₁}, a' x_{k₁})⟩`,
`k₁ = assign (a − a')` = `σ k` if `(a − a') x_k = 0` for some `k ∈ P`, and `k₀` otherwise.

`saving_gen` (`= sGen T`, every class), `saving_one` (`= sOne T`, class `k₁`), `saving_zero` (`= sZero T`, other
classes), `delta_placementA` (`δ_k = √2`), `sum_saving`, `bval_placementA`, `ratio_placementA`, `nOne_ge`
(each merge is assigned at least `g − 1` rank-one differences), `nOne_eq` (exactly `g − 1` for `k ≠ k₀`), and the
three theorems of §2. At `T = 10⁴` the formula of `ratio_placementA` gives 0.48279, 0.58247, 0.64111, 0.52422,
0.55791 for `(q,m,p) = (2,2,3), (2,3,3), (2,4,3), (3,2,4), (4,2,5)`: the referee's table (`review-q1.md` §2).

### Cap (`FiltCap.lean`). Proved from `IsCNInterp γ`.

`dist_le_of_CN` (`|z γ_t(x,y)| ≤ (1−t)|zx| + t|zy|`, from one (CN_t) instance and the triangle inequality),
`edge_bound` (the weighted saving of an edge is `≤ |β(n) β(n')|`), `beta_sq_bound` (two (CN_t) applications),
`balanced_sum` (the cross terms equal the subtracted terms), `sum_hub_sq_le`, `cap_arith` (Cauchy–Schwarz and
the final algebra), **`cap_two`** (Theorem 3.2), `cap_balanced_crossing` (`min(b_k,b_l)/E ≤ 1/√2`),
`net_balanced`, `net_crossCount` (`g²(g²−g)` ordered crossing edges), **`cap_net`** (Cor. 3.4).
`card_filter_eq_sum_deg`: the second count in `BalancedPair` is the paper's `Σ_{n∈G∩G'} deg n`.

## 4. Proved / assumed / untouched, against the paper's Theorem A

**(a) Proved in Lean.**
- The filtration `F^{f,x}`; Lemma 1.1(b); the distance is well defined; every apartment is Euclidean (for the
  function `filtDist`); the subspace formula.
- §4.2 first paragraph: `W_a`, hubs on planes, collinear ⇔ same hub, skew planes for generic edges, rank-one
  planes meet in a point (in the form `W_a = h ⊕ (W_a ∩ W_{a'})`), all hubs distinct, `δ_k = √2`.
- Prop. 2.1 (`prop:generic`) in full; the rank-one paragraph with exact distances instead of Lemma 1.4.
- The counts used: `g²` nodes, `(g−1)(g−q)` generic and `(g−1)(q+1)` rank-one partners, `g−1` collinear partners
  per class, each merge assigned `≥ g−1` (and `= g−1` for `k ≠ k₀`).
- The value: exact at every `T > 0`; limit exactly `valA`; `> valA − ε` eventually; `< valA` always.
- `valA = 1/√2 − ((q+1)/√2 − 1)/(g+1) < √(g/(2(g+1))) < 1/√2`; `valA → 1/√2` on the nets of `F_q^m`.
- Theorem 3.2 and Cor. 3.4 (the upper bound of Theorem A) in every (CN) pseudometric space; balance of the net
  level; `E_×`.
- "On every balanced set `C` of generic edges": value of the placement `= sGen T/√2 → 1/√2` on every set of
  generic edges; `≤ 1/√2` for every placement when a pair of merges is balanced; the set of all generic edges is
  balanced (`X_q(P)` when `m = 2`).
- For every finite field, every `m ≥ 2`, every family of `p ≥ 2` pairwise independent slopes (no use of the
  characteristic; `p ≤ q+1` is automatic and is not a hypothesis).

**(b) Assumed, as a hypothesis in the statement (no `axiom`).**
- `FiltModel K V`: there is a pseudometric space `Y` with a (CN) interpolation map and a map `pt` from
  filtrations such that `dist (pt F) (pt G)` is the Euclidean distance of the level vectors whenever `F`, `G`
  have a common adapted basis. This is Fact 1.2 (`fact:cat`). It is used **only** to put the two halves in one
  space (`theoremA`, `theoremA_iSup`, `theoremA_F2`). Neither half uses it.
- `IsCNInterp γ` in the cap (as in `Bimedian.lean`): the space has an interpolation map with (CN_t) against every
  point. A CAT(0) space has one. Proved for inner product spaces (`isCNInterp_inner`).

**(c) Not touched.**
- Lemma 1.1(a) (any two filtrations have a common adapted basis). Not needed for the placement: every pair used
  comes with an explicit common basis. Without it `filtDist` is `0` by convention on pairs with no common basis.
- That `filtDist` is a metric (triangle inequality across apartments) and that the space is CAT(0) / Cone(Δ) × ℝ.
- `F_CAT` as a supremum over all CAT(0) spaces (a class-sized supremum); stated as the two halves instead.
- Lemma 1.4 (far legs) in general, with its `O(1/T)`; Lemma 6.1; the optimality remarks for rank-one edges.
- Cor. 2.2 / `cor:quot` (quotients); `lem:XD` beyond the balance of `X_q(P)` (`E_D`, the partition into copies);
  the averaged form `(1/p)Σ_k b_k ≤ √(E E_×/2)` of Cor. 3.4 (only `min_k b_k/E ≤ √(g/(2(g+1)))` is proved);
  everything about prices (Theorem B and after); the numerical checks.

## 5. What the formalisation made visible

1. **The bound of Theorem A is not attained by the placement at any finite `T`** (`value_placementA_lt`):
   `sGen T < 1`, `sOne T < √2` and `sZero T < 0` for all `T`. The display "`min_k b_k/E ≥ …` as `T → ∞`" is true
   as a statement about the limit (`tendsto_value_placementA`: the limit is exactly `valA`), and `F_CAT ≥ valA`
   is a supremum. The savings of the non-assigned classes on rank-one edges are **negative** at every finite `T`
   (`2T − 2√(T²+1)`), which is the paper's "`≥ 0` up to `O(1/T)`".
2. **Rank-one edges whose kernel slope is not in `P`** (only when `p < q+1`). The paper says "the same recipe or
   legs orthogonal to all hubs". The Lean placement uses the same recipe with a fixed class `k₀`; then `k₀`
   receives more than the other merges and the minimum over the merges is unchanged. The second alternative is
   not formalised; in `q1-notes.md` Cor. 2.2 it needs extra coordinates, which `𝒞_{m+2}(q)` does not have.
3. **`δ_k = 0`.** The paper's `b_k = (L − H_k)/δ_k` is undefined when all hubs of a merge coincide. In Lean
   `x/0 = 0`, so such a placement has `b_k = 0` and value `≤ 0`; `cap_net` covers it by this convention, and
   `cap_two` assumes `δ_k, δ_l > 0`.
4. **The cap was not in Lean before.** `Bimedian.lean` has Prop. 3.1 and the convexity of the metric; Theorem 3.2
   (sum over the edges, balance, Cauchy–Schwarz) and Cor. 3.4 are new here. The proof of `thm:cap2` goes through
   as written; it uses three (CN_t) instances per ordered edge for `|ββ'|²`, one per leg for convexity, and balance
   in the form `Σ_e φ(G_k(e⁺), G_l(e⁻)) = Σ_e φ(G_k(e⁺), G_l(e⁺))` for every `φ`.
5. **What the placement needs from the building is less than Fact 1.2**: only that each of the pairs
   (leg, other leg of the edge), (leg, hub of its node), (hub, hub of the same merge) lies in a common apartment.
   No triple is used. The hub–hub distances between different merges, and Lemma 1.1(a), are not used.

## 6. Where the formal statement differs from the paper's

1. **`F_CAT`** is not defined. `theoremA` gives, in one space `M`: placements of value `> valA − ε` for every `ε`,
   and value `≤ cap` for all placements; `theoremA_iSup` is the supremum over placements in `M`. The upper bound
   holds in every (CN) space (`theoremA_upper`), which is the paper's "over all CAT(0) spaces" half.
2. **CAT(0)** is replaced by `PseudoMetricSpace` + `IsCNInterp γ` (no completeness, no uniqueness of geodesics,
   distance zero allowed between different points), as in `Bimedian.lean`. This is weaker than CAT(0), so the cap
   is proved for a larger class of spaces.
3. **Edges are ordered pairs.** Sums over edges are half the sums over ordered pairs; `numEdges = |E_ord|/2`;
   `leg (n, n')` is the leg at `n`. `L_sub_H` is the translation.
4. **`δ_k`** is the supremum over all pairs of groups (including `G = G'`, distance 0) instead of the maximum
   over `G ≠ G'`; the same number when there are two groups. See also §5.3.
5. **Balance** (`BalancedPair c k l`) is stated for one ordered pair of merges, with `Σ_{n∈G∩G'} deg n` written
   as a count of ordered edges; `card_filter_eq_sum_deg` gives the paper's form. For a symmetric edge set it is
   symmetric in `(k, l)`.
6. **Filtrations** are functions `ℝ → Submodule K V`; `filtDist` is defined on all pairs of such functions.
   `IsFiltration` is proved for the points used and is not part of any hypothesis.
7. **The space is `K² × K^m`** with `K` any finite field; `q = Fintype.card K`, `g = q^m` appear as real casts.
   `P` is an index type with representatives `x k`; "`p ≥ 2`" is `2 ≤ Fintype.card P`. The cyclic order is any
   fixed-point-free permutation `σ`.
8. **Generic** is `Function.Injective b.mulVec`; `generic_iff_rank` identifies it with `rank = 2`.
9. **The complement `R`** of `W ⊕ W'` and the complement `C ⊇ W ∩ W'` of `h ⊕ h'` are chosen once per unordered
   pair by `Classical.choose`; the distances do not depend on the choice.
10. **Rank-one edges**: exact distances `√(T² − √2 T + 1)` and `√(T² + 1)` replace Lemma 1.4's asymptotics.
11. `theoremA` requires `m ≥ 2` (as the paper); the upper bound alone holds for `m ≥ 1`.

## 7. Towards removing the hypothesis `FiltModel`

In increasing order of cost.

- **Lemma 1.1(a)** (two filtrations have a common adapted basis): elementary (two flags have a common adapted
  basis, by induction on the dimension or via the graded pieces of the notes' proof). Mathlib has no such lemma.
  With it `filtDist` is the paper's `d` on all pairs of filtrations. Estimate: a few hundred lines.
- **Triangle inequality for `filtDist`.** Needs either the retraction onto an apartment centred at a chamber
  (1-Lipschitz, the building axiom "two apartments containing two chambers are isomorphic fixing them"), or a
  direct proof for flags of a vector space. Mathlib has no buildings and no Coxeter-complex geometry of this kind.
- **(CN) for the filtration space.** The paper's route is B–H II.10A.4 (spherical buildings are CAT(1)) and
  II.3.14 (Euclidean cones over CAT(1) spaces are CAT(0)); Mathlib has neither CAT(κ) spaces nor cones. A route
  that avoids CAT(1): prove (CN) for a midpoint `m` of `x, y` against `z` using an apartment containing `m`'s
  segment and the retraction onto it centred at a chamber containing the germ of the segment at `m`. This needs
  the same building axiom, in the form "for any filtration `z` and any segment in an apartment, there is an
  apartment containing `z` and an initial piece of the segment at each point" (a statement about flags and
  adapted bases, provable by linear algebra in type `A`).
- **Shortcut for the lower bound only.** `F_CAT ≥ valA` needs *some* CAT(0) space containing an isometric copy
  of the finite point set of the placement (legs, hubs) for each `T`. The cap is already unconditional, so this
  is the only use of `FiltModel` that matters. It does not obviously avoid the building: the hubs alone are all
  the points of `PG(m+1, q)` outside `M`, pairwise at `√2`, with every node plane a pod.
- **`IsCNInterp`**: a Mathlib definition of CAT(0) (or of Busemann/CN spaces) would let the cap be stated for
  `[CAT0Space X]`. Until then the hypothesis is the definition.

## 8. Reproduce

```
cd research/ports/lean
lake build                                   # 18306 jobs; prints the 52 axiom lines of FiltAxioms
                                             # (plus 11 from the older files' own checks)
lake env lean PortsLean/FiltAxioms.lean      # only the axiom lines
```
