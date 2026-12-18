# Two cuts of the full 3×3 level

**Conditional on [OpenAI, Theorem 1.1](https://raw.githubusercontent.com/mathcommunity/oai-math-revised/7711c1056b3f1aa05e00e7ed2db2d25c0c98cf41/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2).**
The [local proof](Grid33TwoCuts.lean) assumes Euclidean prices (`EP`).
The [external Lean replay](#full-check) constructs them from the every-field
spectral plane in Counting Room. The PR review covered the local proof only.

This addresses [Conjecture 8.1](engine2-decorrelated.md#87-where-this-leaves-the-cap-and-the-open-conjecture)
([Conjecture 4.15 in the paper](https://hexagonmath.org/pdf/2611.00149v1#page=12)).
Write $\lambda=\log_2 N$ for an alphabet of size $N\ge 2$. Assuming Theorem 1.1,
the lower bounds hold over every field, with no restriction on the number of summands.

* For the network cost $S=\sum_i 2^{c_i}$, the argument gives
  $\log_2 S\ge 9.32552\lambda-9.39226$. This exceeds $9\lambda$ for
  $N\ge485{,}200{,}000$, including every binary block length of at least
  29 bits. The case $N=1$ is immediate. The range
  $2\le N<485{,}200{,}000$ remains open here.
* For the two cuts in §8.4, the minimum sum of cheaper ranks is
  $N^{4+4\sqrt{2}+o(1)}$. The lower bound transfers to $S$. The matching
  upper bound applies only to the two-cut relaxation.

## From networks to two tensors

Let $r(T)$ be the flattening rank across row c versus rows a,b, and $s(T)$
the analogous rank across column 3 versus columns 1,2. These are
the [Srow and Scol cuts of §8.4](../lean/EthFollowup/Barriers/DecorrelatedGrid33.lean).
For the full level tensor $G$, put

$$
P_2(N)=\min_{G=R+C}\bigl(r(R)+s(C)\bigr)
=\min_{G=\sum_i T_i}\sum_i \min\lbrace r(T_i),s(T_i)\rbrace.
$$

Group each term by its cheaper cut and use rank subadditivity. Conversely,
$R,C$ themselves give an admissible list. A row network has $r(T_i)$ at most
the product of the two bond dimensions incident to row c, hence at most
$2^{c_i}$ under the convention of counting each bond once. The same holds
for a column network and $s$. Thus $P_2(N)\le S$.

Mark a cell by two signs. The first is $-$ in row c and $+$ elsewhere.
The second is $-$ in column 3 and $+$ elsewhere. The 18 edges of $G$
join cells in different rows and different columns. Each carries a separate
identity of dimension $N$. Grouping by the signs at its two ends gives

| Ends | Edges | Cuts crossed |
|---|---:|---|
| $--$ to $++$ | 4 | both |
| $-+$ to $+-$ | 4 | both |
| $-+$ to $++$ | 4 | row only |
| $+-$ to $++$ | 4 | column only |
| $++$ to $++$ | 2 | neither |

For each of the two wires crossing neither cut, fix both ends to the
same label. This takes submatrices on both cuts. Conversely, restoring
those wires tensors each summand with a factor of rank one on each cut.
Hence $P_2(N)$ is unchanged. We use $G$ for the reduced tensor below.

## Price of adding the two groups

All references below use the unrefereed 10 December 2026 community revision
of the OpenAI manuscript (PDF SHA-256
`c47ed2b56e4605fb957562dcfc4c1b89aa675f66085d877992b838f65abce239`).

Use [Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.1](https://raw.githubusercontent.com/mathcommunity/oai-math-revised/7711c1056b3f1aa05e00e7ed2db2d25c0c98cf41/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2),
following the moving centers in [Corollary 6.2](https://raw.githubusercontent.com/mathcommunity/oai-math-revised/7711c1056b3f1aa05e00e7ed2db2d25c0c98cf41/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=30).
Give each of the 32 wire ends its own position, even if two ends belong
to the same cell. Positions can coincide. Let $T$ be the sum of the 16
wire lengths. Their product has price $T\lambda$.

Take a minimizing $G=R+C$ and write $r=r(R)$, $s=s(C)$. Place the two sides of the
row cut at two row hubs distance 2 apart. A rank factorization of $R$
uses a single wire of dimension $r$ between them. Omit zero groups. Move each index to
its designated terminal by attaching an identity of dimension $N$ and
contracting at its hub. The terminal tensor still has the entries of
$R$. Do the same for $C$ with two column hubs distance 2 apart. If the
sum of the 32 travel distances is at most $M$ for each orientation, then

$$
H(R)\le 2\log_2 r+M\lambda,\qquad H(C)\le 2\log_2 s+M\lambda.
$$

Here independent wire prices add, local maps cannot increase price and
unused sites do not affect price. The two factorizations can therefore
use different hubs while their outputs have identical placements.

Let $W$ be the normalized mean width of the terminal set. In the plane
this is half the perimeter of its convex hull. Our placements have diameter
at least 2, so $W\ge 2$. On these sites $2^{H/W}$ adds on direct sums.
Local addition of blocks takes the direct sum to $R+C$. With $p=2/W$,

$$
2^{(T-M)\lambda/W}\le r^p+s^p\le 2\left(\frac{r+s}{2}\right)^p.
$$

A zero group contributes zero to the sum of powers. The second step
uses concavity for $0<p\le 1$.
We have already summed the terms within each orientation, so this is the
only addition at the terminals. Taking logs gives

$$
\log_2 P_2(N)\ge \frac{T-M}{2}\lambda-\left(\frac W2-1\right). \tag{1}
$$

This goes beyond the certificates in §8.2. Each rank supplies a different
factorization of its own group, and a common Euclidean price compares
their sum with the target.

## Finite placements

Use row hubs $(\pm1,z)$ and column hubs $(z,\pm1)$, matching the signs
above. For the first four rows of the edge table, place the endpoints at
the following pairs of sites in order.

$$
(0,4),\quad (6,2),\quad (7,3),\quad (1,5).
$$

The same $++$ block thus sends indices to three different sites.
The two columns below give alternative placements. All coordinates are
exact decimals.

| Site | Lower threshold, $z=0.876$ | Steeper slope, $z=0.875$ |
|---|---|---|
| 0 | $(-7.734,-7.734)$ | $(-7.75,-7.75)$ |
| 1 | $(0.891,-5.665)$ | $(0.875,-5.68)$ |
| 2 | $(5.307,-4.550)$ | $(5.32,-4.56)$ |
| 3 | $(2.747,0.947)$ | $(2.75,0.95)$ |
| 4 | $(2.021,2.021)$ | $(2,2)$ |
| 5 | $(0.947,2.747)$ | $(0.95,2.75)$ |
| 6 | $(-4.550,5.307)$ | $(-4.56,5.32)$ |
| 7 | $(-5.665,0.891)$ | $(-5.68,0.875)$ |

Join the sites in order and return to 0. If the tour has length $P$, then
$W\le P/2$ since the total variation of each projection covers its range
twice. We can therefore use $P/4$ in place of $W/2$ in (1).

| Bound | Lower threshold | Steeper slope |
|---|---:|---:|
| Lower bound on $T$ | 178.2397167272 | 178.486708 |
| Upper bound on $M$ | 159.588675798 | 159.834388 |
| Upper bound on $P/4$ | 10.39226 | 10.4120445 |

These checks only require squaring rational numbers. For example, the
first column has four wires of length $\sqrt{190.32005}$, four of length
$\sqrt{194.320898}$ and eight of length $\sqrt{70.76488}$. The second
column uses integer square roots after scaling coordinates by a million,
adding one unit for each upper estimate. The resulting bounds are

$$
\log_2 P_2(N)\ge
\max\lbrace 9.32552\lambda-9.39226,\ 9.32616\lambda-9.4120445\rbrace.
$$

The first exceeds $9\lambda$ at $\lambda\ge28.854$ since
$0.32552\cdot28.854>9.39226$. In integers,
$485200000^{500}\ge 2^{14427}$ gives the advertised threshold.
For small $N$ the $N^8$ result of §8.4 still applies.

## Sharp asymptotic exponent for the two cuts

**Lower bound.** Use row hubs $(\pm1,0)$ and column hubs $(0,\pm1)$.
For $t\ge1$ put $a=(t+1)/2$ and $c=(a-1)/t$. At an endpoint with signs
$i,j$ use $(ia,ja)$ for a doubly crossing wire, $(ia,c)$ for a row-only
wire, and $(c,ja)$ for a column-only wire. The hull is a square of width
$W=4a$. Write $A=4+4\sqrt{2}$. Summing over the four bundles gives

$$
T=4Aa,\qquad M=16\sqrt{(a-1)^2+a^2}+8\sqrt{(a-1)^2+c^2}+8\sqrt{a^2+(1-c)^2}.
$$

The last two radicals equal $c\sqrt{t^2+1}$ and $(a/t)\sqrt{t^2+1}$.
Consequently $M=2A\sqrt{t^2+1}$. With $X=A\lambda$, (1) becomes

$$
\log_2 P_2(N)\ge X(t+1-\sqrt{t^2+1})-t.
$$

For $N\ge2$ take $t=(X-1)/\sqrt{2X-1}\ge1$. Then
$\sqrt{t^2+1}=X/\sqrt{2X-1}$, giving

$$
\log_2 P_2(N)\ge X-\sqrt{2X-1}.
$$

**Upper bound.** Bundle the four identities of the first type into a single
wire of dimension $N^4$ from $--$ to $++$, and the next four into another
from $-+$ to $+-$. Label these pairs $(X_+,X_-)$ and $(Y_+,Y_-)$ in
the indicated order. The row cut groups $X_+,Y_+$ together, while the
column cut groups $X_+,Y_-$ together.

Apply [Theorem 4.1 of the same paper](https://raw.githubusercontent.com/mathcommunity/oai-math-revised/7711c1056b3f1aa05e00e7ed2db2d25c0c98cf41/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=17)
with both rates 1 and shift zero. It gives an ordinary sum of two tensors
with integral factorizations, valid over every field. Both wire dimensions
are $2^{n+o(n)}$ and each designated rank is at most $2^{\sqrt{2}n+o(n)}$.
For any fixed $\eta>0$ take $n=\lceil(4+\eta)\lambda\rceil$. Eventually
both dimensions exceed $N^4$. Restrict both ends of each wire to $N^4$
matching labels. These are local projections on both cuts.

Tensor each summand with all remaining identities. The four row-only wires
multiply the row rank by $N^4$ and leave the column rank unchanged. The
four column-only wires do the converse. The two unused wires cost no rank
factor. By multiplicativity of matrix rank, taking the sum of the two
rank bounds and then letting $\eta$ decrease to zero gives

$$
\lim_{N\to\infty}\frac{\log_2 P_2(N)}{\log_2 N}=4+4\sqrt{2}.
$$

A factor on the two-row side may depend jointly on both rows. The rank
factorization supplies no bound of the same size for splitting that factor
into two row tensors joined by bonds. The same issue arises for columns,
so this construction leaves the network upper bound open.

## Why (1) alone leaves a finite gap

For $N=2$, even optimizing the positions in (1) cannot reach 9. Here
is a limitation specific to this estimate with two hub pairs of length 2,
$W\ge 2$, and $M$ the larger travel total.

Write the two hub displacements as $2u,2v$ with unit $u,v$ and set
$c=|\langle u,v\rangle|$. Replace $M$ by the average of the two travel
totals, which can only improve the right side. A singly crossing wire
saves at most 1 in $T-M$ by the triangle inequality. For a doubly crossing
wire orient the row displacement as $2u$, so the column displacement is
$\pm 2v$. If the terminal displacement is $dw$ with $w$ unit, the row
travel for the two ends together is at least

$$
\lVert dw-2u\rVert\ge d-2\langle w,u\rangle+
\frac{2(1-\langle w,u\rangle^2)}{d+2}.
$$

Indeed, put $z=d-2\langle w,u\rangle$. The squared norm minus $z^2$
equals $4(1-\langle w,u\rangle^2)$, and the norm plus $z$ is at most
$2(d+2)$. If the latter sum vanishes, the correction term is zero. Apply this also to $\pm v$.
Since $d\le W$ and
$\langle w,u\rangle^2+\langle w,v\rangle^2\le 1+c$
(the largest eigenvalue of $uu^\top+vv^\top$ is $1+c$), the saving
per doubly crossing wire is at most $\lVert u\pm v\rVert-(1-c)/(W+2)$.

Let $a\ge b$ be the two lengths $\lVert u\pm v\rVert$. There are four wires of
each type. At $\lambda=1$ the right side of (1) is at most

$$
4+2(a+b)-\frac{4(1-c)}{W+2}-\frac W2+1
\le 3+c+2(a+b).
$$

The expression decreases for $W\ge 2$. Now $a^2+b^2=4$ and
$c=(a^2-b^2)/4$. Completing squares gives

$$
6-c-2(a+b)=\tfrac{14}{5}+\tfrac{11}{20}a^2-2a+
\tfrac{21}{20}b^2-2b\ge\tfrac{14}{5}-\tfrac{20}{11}-\tfrac{20}{21}>0.
$$

This leaves open other estimates, including ones using all three bonds.
Tensor powering a small decomposition also needs care. A row term tensored
with a column term need not retain either cheap cut.

## Verification scope

[Prices.lean](../lean/EthFollowup/Barriers/Grid33Prices/Prices.lean) states
the hypothesis on finite arrays in the plane. Its function $F=2^{H/2}$
is nonnegative, vanishes at zero, prices the matching wires, bounds
transport and gives product vectors at two hubs value at most one.
The addition rule uses an upper bound $2b$ on the width. To see why it
follows from Theorem 1.1, bound twice every projected range by the sum
of absolute projections of segments totaling at most $4b$ (the predicate
`Shadow`). Gaussian averaging yields $W\le2b$. Raise the spectral sum
inequality to $W/(2b)\le1$ and use subadditivity of that power. At a
single site the zero and nonzero values are 0 and 1. The [adapter](https://github.com/joshsymonds/counting-room/blob/6f5bc82a1391bd442036dba46c2a11454a116e40/research/tulsyan/bridge/Adapter.lean)
formalizes this derivation. The [grid module](https://github.com/joshsymonds/counting-room/blob/6f5bc82a1391bd442036dba46c2a11454a116e40/research/tulsyan/bridge/Grid.lean)
instantiates it with `matrix_spectral_plane` from OpenAI's
[EveryField.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean).

* [Model](../lean/EthFollowup/Barriers/Grid33Prices/Model.lean) expands
  bond assignments, groups products on each side, and freezes the two
  unused wires. The model permits joint access within each side of a cut.
* [Plane](../lean/EthFollowup/Barriers/Grid33Prices/Plane.lean),
  [Polygon](../lean/EthFollowup/Barriers/Grid33Prices/Polygon.lean) and
  [Theorem](../lean/EthFollowup/Barriers/Grid33Prices/Theorem.lean) prove the
  square bound, the first polygon estimate and the integer threshold.
* [Grid33TwoCuts.lean](Grid33TwoCuts.lean) uses the original tensor and
  cuts. Reversing both coordinate orders takes singleton 2 to singleton 0
  in the new model. Lean checks this relabeling and expresses each grouped
  flattening as a sum of products using a basis of its column space.
  The results `Grid33.TwoCuts.rankSum_grid` and `Grid33.TwoCuts.rankSum_nine`
  take the price interface as an explicit argument. This file also
  checks the integer arithmetic for the second placement in `certificate`.
  The accompanying `threshold` lemma assumes a price inequality that this
  file does not prove. Neither lemma enters the main bounds. The first
  placement alone gives the stated alphabet threshold.

The upper bound and the geometric part of the binary obstruction are
informal. The scalar part of the obstruction is checked in Plane.

## Lightweight check

The default `lake build` skips the new modules. Build the dependencies
explicitly and check `research/Grid33TwoCuts.lean` by hand.

From the repository root, with Lean dependencies installed, run

~~~sh
cd lean
lake build EthFollowup.Barriers.DecorrelatedGrid33 EthFollowup.Barriers.Grid33Prices.Theorem
lake env lean ../research/Grid33TwoCuts.lean
~~~

## Full check

The external build keeps the OpenAI import closure out of this repository's
Lake dependencies. [RankBounds.lean](https://github.com/joshsymonds/counting-room/blob/6f5bc82a1391bd442036dba46c2a11454a116e40/research/tulsyan/bridge/RankBounds.lean) proves
`Grid33.TwoCuts.Checked.square`, `linear`, `exponent` and `nine` for this
repository's `Grid33.G`, `Srow` and `Scol`. None has a price hypothesis.
The field and alphabet are in `Type`. The checker requires the axiom
list `[propext, Classical.choice, Quot.sound]` for all four declarations.

From this repository's root, with Python 3 and a recent Git, compare all
six local proof files. The comparison accounts for the import prefix
and two exact comment edits in `Prices.lean` and `Theorem.lean`.

~~~sh
git clone --depth=1 --revision=6f5bc82a1391bd442036dba46c2a11454a116e40 https://github.com/joshsymonds/counting-room.git ../counting-room
python3 research/check-grid33-sources.py ../counting-room
~~~

For the full Lean replay, prepare the [pinned references](https://github.com/joshsymonds/counting-room/tree/6f5bc82a1391bd442036dba46c2a11454a116e40#verify-the-full-grid-result)
in that checkout. Use the original base commit for the three grid sources.
The checker pins their hashes, and later Mathlib compatibility edits on
`main` change one of them. From the PR checkout, run

~~~sh
git clone --depth=1 --filter=blob:none --sparse --revision=2eaec2cca5ba6b9456c8713db59f165b78cc72cc https://github.com/xennygrimmato/math.git ../grid33-base
git -C ../grid33-base sparse-checkout set lean/EthFollowup/Barriers
math_lean="$(cd ../grid33-base/lean && pwd)"
cd ../counting-room
nix run .#check-bridge -- full "$math_lean"
~~~

The checker verifies the hashes of the three upstream grid modules,
compiles them in a separate directory and checks the four rank bounds.
The first build can take hours. See the [verification record](https://github.com/joshsymonds/counting-room/tree/6f5bc82a1391bd442036dba46c2a11454a116e40/research/tulsyan/bridge)
for the hypotheses and dependency pins.

This note grew out of AI-assisted work on [Counting Room](https://github.com/joshsymonds/counting-room/tree/6f5bc82a1391bd442036dba46c2a11454a116e40/research/tulsyan).
The [earlier argument](https://github.com/joshsymonds/counting-room/blob/d32ca13490c60f6b52aad57cde55dd80d04f9b84/research/crossing/Grid.md)
uses three hubs per orientation and gives the smaller exponent $6\sqrt{2}$.
