# Primitive roots do NOT reduce to the engine (honest negative)

Date 7 Dec 2026. Verdict: **the counting+finding method does not compute a primitive root mod `p` in
`p^{o(1)}`, and combining it with our subexponential factoring does not help beyond the classical
`p^{1/4+ε}` bound.** The obstruction is sharp and is the same family as `notes.md §6.1/§6.2` (an unbounded
product / a high-degree condition). This note states it precisely, contrasts it with the least quadratic
non-residue (which *does* reduce, because it is the degree-2 case), and records the verified identities.

## 1. The three descriptors and the one criterion

The engine counts solutions of **constant-size** level-0 descriptions: a fixed number of variables,
products `x·y`, linear chains (coefficient mass ≤ 32/side) and comparisons, giving `U=O(n)` and time
`T_C(n)=2^{O(n/√log n)}`. If a description has `s` product slots, `c_S=Θ(s)`, `c₀=2²²c_S`, and
`U=c₀·O(n)=Θ(s·n)`; the engine time becomes `2^{O(sn/√log(sn))}`. With `s=Θ(1)` this is `2^{O(n/√log n)}`
(good); with `s=Θ(n)` (as modular exponentiation forces) it is `2^{O(n²/√log n)} ≫ 2^n` (useless).

**Criterion.** A problem reduces iff its indicator/weight is expressible with `O(1)` products. The pivotal
operation for multiplicative structure mod `p` is **`x^e mod p`**, and:

- `e` a **fixed constant** (e.g. `y²`, `y³`): `O(1)` products. Fine.
- `e` of `Θ(log p)` bits (a generic divisor/exponent): `Θ(log p)` products by repeated squaring, and there
  is no shorter straight-line program for a generic exponent. **Not fine.**

## 2. Why primitive roots hit the bad case

`g∈F_p^*` is a primitive root iff `ord_p(g)=p−1`, iff for every prime `q∣p−1`,
`g^{(p−1)/q} ≢ 1 (mod p)`, iff for every prime `q∣p−1`, `g` is **not** a `q`-th power residue. Indeed

> `g^{(p−1)/q} ≡ 1 (mod p)  ⟺  g ∈ (F_p^*)^q  ⟺  ∃y: g ≡ y^q (mod p)`,

because `x↦x^q` has image the unique subgroup of order `(p−1)/q`, whose elements are the `(p−1)/q`
solutions of `z^{(p−1)/q}=1`. (Verified: `#{1≤g<p: g^{(p−1)/d}≡1}=(p−1)/d` for every `d∣p−1`, and the
"image of `x↦x^q`" and "kernel-style `g^{(p−1)/q}≡1`" sets coincide, for `p∈{7,11,13,31,101}`:
`check.py §B2`.)

Now count primitive roots `≤ X` by inclusion–exclusion over the radical `rad(p−1)=∏q`:
```
#{g ≤ X : g primitive root} = Σ_{d | rad(p−1)} μ(d) · #{g ≤ X : g^{(p−1)/d} ≡ 1 (mod p)}
                            = Σ_{d | rad(p−1)} μ(d) · #{g ≤ X : g is a d-th power mod p}.
```
(The full-range case `X=p−1` collapses to `Σ_{d∣p−1} μ(d)(p−1)/d = φ(p−1)` — verified `== totient ==`
direct order count for all primes `3≤p<200`, `check.py §B1`.) The number of terms is
`2^{ω(p−1)} ≤ τ(p−1) = p^{o(1)}`, which is fine. **The fatal factor is inside each term:**
`#{g ≤ X : ∃y, g ≡ y^d (mod p)}` requires the descriptor `g = y^d mod p`, i.e. `y^d`.

For a generic `p`, `p−1` has a **large prime factor** `q`. The extreme, common case is a **safe prime**
`p = 2q+1` with `q` prime: then `rad(p−1)=2q`, `q=(p−1)/2 = Θ(p)`, and the term `d=q` (or the equivalent
"not a `q`-th power" clause) needs `y^q` with `q=Θ(p)`, i.e. `log₂q = Θ(log p) = Θ(n)` products. So
`s=Θ(n)`, `U=Θ(n²)`, engine time `2^{O(n²/√log n)} ≫ 2^n = p`. (Safe primes: for
`p=5,7,11,23,47,59,83,107,…` the largest prime factor of `p−1` is `(p−1)/2`, and
`#primitive roots = φ(p−1)`, so the primitive-root condition genuinely involves that large `q`:
`check.py §B3`.)

There is no way around the large `q`: a primitive root must fail the `q`-th-power test for the **largest**
prime `q∣p−1`, and that test is intrinsically a degree-`q` condition. **COUNT is blocked.** Consequently
FIND (count + bisection) is blocked: there is no `p^{o(1)}` count of primitive roots `≤ X` to bisect on.

## 3. Factoring does not rescue it

Our factoring note gives `minFac`, hence the full factorisation of `p−1` (an `n`-bit number), in
`2^{O(n/√log n)} = p^{o(1)}`. This helps *testing*: given `p−1 = ∏qᵢ^{aᵢ}`, a candidate `g` is tested as a
primitive root in `poly(n)` time (compute `g^{(p−1)/qᵢ} mod p` for each of the `ω(p−1)=O(n/log n)` primes
`qᵢ`). But testing was never the bottleneck. The bottleneck is the **search**: deterministically one must
try `g = 2,3,…` up to the least primitive root `ℓ(p)`, and

> `ℓ(p) = O(p^{1/4+ε})` (Burgess, *On character sums and primitive roots*, 1962), and this is the best
> known **unconditional** bound; no smaller unconditional bound is proven.

So factoring + search is `p^{1/4+ε}·poly(n)` — the classical deterministic bound, unchanged. The engine
would need to shortcut the *search*, i.e. to COUNT primitive roots `≤ X` in `p^{o(1)}` and bisect, exactly
the step §2 shows is impossible. **Net result: no improvement.** (Under GRH the least primitive root is
`O((log p)^6)` by Shoup, so GRH already gives polylog by trial — but the brief asks for the *unconditional*
engine route, and that does not exist.)

## 4. Contrast: least quadratic non-residue DOES reduce (the `q=2` case)

The least QNR is the primitive-root problem's degree-2 shadow: `g` a QNR `⟺` `g` not a square `⟺`
`¬∃y: g≡y² (mod p)`, and `y²` is **one** product. Counting squares in a prefix block is therefore a
constant-size pattern, and prefix search gives the least QNR in `p^{o(1)}` — this is exactly
`01-classnumber-v2` (`lqnr_TM_rate`, machine-checked, via `NR(π)=r−z₀−(S−z₀)/2`). (We verified the
degree-2 facts: `#nonzero QR = (p−1)/2` via `y²`, and least QNR `= 3,2,5,2,11` for `p=7,13,23,101,1009`:
`check.py §C`.) It is *also* poly-time from OpenAI's quasi-RH (entry 003: `n(p)≤C(log p)^A`). So the least
QNR is **not** a new result — but it is the clean boundary of what reduces: **degree 2 yes, degree `=` a
large prime factor of `p−1` no.** Primitive roots sit on the wrong side.

## 5. Summary

| object | characteristic condition | descriptor degree | reduces? |
|--------|--------------------------|-------------------|----------|
| quadratic residue / least QNR | `∃y: g≡y² (mod p)` | 2 (O(1) products) | **yes** (class-number note; also poly-time) |
| `q`-th power residue, `q` fixed small | `∃y: g≡y^q` | `q` = O(1) | yes |
| `q`-th power residue, `q` = large prime ∣ `p−1` | `∃y: g≡y^q`, `log q=Θ(log p)` | `Θ(n)` products | **no** |
| **primitive root** | not a `q`-th power for **every** prime `q∣p−1` (incl. the largest) | `Θ(n)` products | **no** |

Best deterministic primitive-root bound stays `p^{1/4+ε}` (Burgess) + `p^{o(1)}` factoring of `p−1`; the
engine gives no improvement. This is a genuine, clean "does not work, because…", and it pins the reason to
the degree of the multiplicative condition. Identities in §1–§4 are numerically verified in `check.py §B,§C`.
