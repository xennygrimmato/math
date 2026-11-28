#!/usr/bin/env python3
"""A bilinear algorithm with 6 products for the product of two symmetric 2x2 matrices over F2.

A = [[a11,a12],[a12,a22]], B = [[b11,b12],[b12,b22]] (inputs x0..x5 = a11 a12 a22 b11 b12 b22).
Each entry of AB is a bilinear form a^T C_t b; a bilinear algorithm with r products
(l_i(a) m_i(b)) exists iff span{C_t} lies in the span of r rank-one 3x3 matrices l_i m_i^T.
We look for the least d such that some space W, span{C_t} <= W, dim W = d, is spanned by the
rank-one matrices it contains (enumerating W = span{C_t} + span(extra vectors)).  The algorithm
found is written as a circuit file (every gate a linear form in a times a linear form in b) for
verify_circuit.py.  Together with MC(sym22) >= 6 (both programs), this gives bilinear rank 6.

usage: bilinear_sym22.py <out_circuit_file>
"""
import itertools
import sys

E = lambda i, j: 1 << (3 * i + j)
C = {"c11": E(0, 0) ^ E(1, 1), "c12": E(0, 1) ^ E(1, 2), "c21": E(1, 0) ^ E(2, 1), "c22": E(1, 1) ^ E(2, 2)}
rank1 = {}
for a in range(1, 8):
    for b in range(1, 8):
        rank1[sum(E(i, j) for i in range(3) for j in range(3) if (a >> i) & 1 and (b >> j) & 1)] = (a, b)


def reduce(v, basis):
    for w in basis:
        v = min(v, v ^ w)
    return v


def add(basis, v):
    v = reduce(v, basis)
    if v:
        basis = sorted(basis + [v], reverse=True)
    return basis, bool(v)


U = []
for v in C.values():
    U, _ = add(U, v)
assert len(U) == 4
comp = []
for i in range(9):
    b, new = add(U + comp, 1 << i)
    if new:
        comp.append(1 << i)


def span(vs):
    s = {0}
    for v in vs:
        s |= {x ^ v for x in s}
    return s


found = None
for d in range(4, 8):
    for extra in itertools.combinations(range(1, 1 << len(comp)), d - 4):
        vecs = U + [reduce(sum(comp[i] for i in range(len(comp)) if (m >> i) & 1), []) for m in extra]
        W = span(vecs)
        if len(W) != 1 << d:
            continue
        R, basis = [], []
        for w in sorted(W):
            if w in rank1:
                basis, new = add(basis, w)
                if new:
                    R.append(w)
        if len(R) == d:
            found = R
            break
    if found:
        break
print("least d:", len(found))
# express each target in the basis R of rank-one matrices
n = 6
lines = [f"# problem sym22 n={n} ands={len(found)} (bilinear algorithm found by bilinear_sym22.py)",
         "# generator indices: 0 = constant 1, 1..n = inputs x0..x(n-1), n+1+i = gate i"]
for w in found:
    a, b = rank1[w]
    lines.append("G " + " ".join(str(1 + i) for i in range(3) if (a >> i) & 1) + " | "
                 + " ".join(str(4 + j) for j in range(3) if (b >> j) & 1))
for name, c in C.items():
    for sub in range(1, 1 << len(found)):
        s = 0
        for i, w in enumerate(found):
            if (sub >> i) & 1:
                s ^= w
        if s == c:
            lines.append(f"O {name} " + " ".join(str(n + 1 + i) for i in range(len(found)) if (sub >> i) & 1))
            break
    else:
        raise SystemExit("target not in span")
open(sys.argv[1], "w").write("\n".join(lines) + "\n")
print("written", sys.argv[1])
