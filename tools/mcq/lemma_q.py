#!/usr/bin/env python3
"""Independent exhaustive check of Lemma Q (second implementation; the first is `mcq lemmaq`).

Lemma Q.  Let u, v be Boolean functions of degree <= 2 such that u*v also has degree <= 2.
Then the quadratic part of u*v lies in  span{q(u), q(v)} + (a form of rank <= 2),
where q(f) is the quadratic part of the ANF of f (the alternating form of f).

Differences from the Rust check: no kernel computation (every v of degree <= 2 is tried and
the degree of u*v is tested directly), rank <= 2 is tested by the Plucker relations instead
of Gaussian elimination, and for n <= 5 the function u runs over ALL functions of degree <= 2
(no normal form).  For n = 6, u runs over the Dickson normal forms
    x0,  Q_h = x0x1 + .. + x(2h-2)x(2h-1),  Q_h + x(2h)     (h = 1, 2, 3)
which represent every non-constant function of degree <= 2 up to an invertible affine
substitution and adding a constant (both preserve the statement).

usage: lemma_q.py [n ...]      default: 3 4 5 6
"""
import sys
import numpy as np
from numba import njit


@njit(cache=True)
def mobius(f, n):
    for i in range(n):
        mask = np.uint64(0)
        for p in range(1 << n):
            if (p >> i) & 1 == 0:
                mask |= np.uint64(1) << np.uint64(p)
        f ^= (f & mask) << np.uint64(1 << i)
    return f


@njit(cache=True)
def run(n, us, basis, himask, pair_pos, dec):
    """for every u in us and every v in span(basis): if deg(u*v) <= 2, test the conclusion.
    returns (pairs with deg(uv) <= 2, pairs where q(uv) not in span(q(u), q(v)), failures)"""
    d = len(basis)
    npairs = len(pair_pos)
    cnt = 0
    nontriv = 0
    fails = 0
    for u in us:
        au = mobius(u, n)
        qu = 0
        for p in range(npairs):
            if (au >> pair_pos[p]) & np.uint64(1):
                qu |= 1 << p
        v = np.uint64(0)
        for s in range(1 << d):
            if s > 0:
                j = 0
                while (s >> j) & 1 == 0:
                    j += 1
                v ^= basis[j]
            w = u & v
            aw = mobius(w, n)
            if aw & himask:
                continue
            cnt += 1
            av = mobius(v, n)
            qv = 0
            qw = 0
            for p in range(npairs):
                if (av >> pair_pos[p]) & np.uint64(1):
                    qv |= 1 << p
                if (aw >> pair_pos[p]) & np.uint64(1):
                    qw |= 1 << p
            if qw != 0 and qw != qu and qw != qv and qw != (qu ^ qv):
                nontriv += 1
            if not (dec[qw] or dec[qw ^ qu] or dec[qw ^ qv] or dec[qw ^ qu ^ qv]):
                fails += 1
    return cnt, nontriv, fails


def main(n):
    N = 1 << n
    x = [sum(1 << p for p in range(N) if (p >> k) & 1) for k in range(n)]
    full = (1 << N) - 1
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    basis = [full] + x + [x[i] & x[j] for i, j in pairs]
    himask = sum(1 << p for p in range(N) if bin(p).count("1") >= 3)
    pair_pos = np.array([(1 << i) | (1 << j) for i, j in pairs], dtype=np.uint64)
    # rank <= 2 (decomposable or zero) by the Plucker relations c_ij c_kl + c_ik c_jl + c_il c_jk = 0
    pidx = {p: t for t, p in enumerate(pairs)}
    dec = np.ones(1 << len(pairs), dtype=np.bool_)
    quads = [(a, b, c, d) for a in range(n) for b in range(a + 1, n) for c in range(b + 1, n) for d in range(c + 1, n)]
    for f in range(1 << len(pairs)):
        g = lambda i, j: (f >> pidx[(i, j)]) & 1
        for a, b, c, d in quads:
            if (g(a, b) & g(c, d)) ^ (g(a, c) & g(b, d)) ^ (g(a, d) & g(b, c)):
                dec[f] = False
                break
    if n <= 5:
        us = []
        for s in range(1 << len(basis)):
            u = 0
            for j in range(len(basis)):
                if (s >> j) & 1:
                    u ^= basis[j]
            us.append(u)
        what = f"all {len(us)} functions u of degree <= 2"
    else:
        us = [x[0]]
        q = 0
        for h in range(1, n // 2 + 1):
            q ^= x[2 * h - 2] & x[2 * h - 1]
            us.append(q)
            if 2 * h < n:
                us.append(q ^ x[2 * h])
        what = f"{len(us)} Dickson normal forms u"
    cnt, nontriv, fails = run(n, np.array(us, dtype=np.uint64), np.array(basis, dtype=np.uint64), np.uint64(himask), pair_pos, dec)
    print(f"n={n}: {what} x all {1 << len(basis)} functions v of degree <= 2: {cnt} pairs with deg(uv) <= 2, "
          f"{nontriv} of them with q(uv) outside span(q(u), q(v)), failures of Lemma Q: {fails}")
    return fails


if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1:]] or [3, 4, 5, 6]
    bad = sum(main(n) for n in ns)
    print("LEMMA Q:", "holds in all cases checked" if bad == 0 else "FAILS")
    sys.exit(1 if bad else 0)
