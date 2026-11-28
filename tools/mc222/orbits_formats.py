#!/usr/bin/env python3
"""Orbit representatives of first-gate planes for the formats of README_formats.md.

Written separately from the Rust code (src/main.rs, src/bin/mcwide/) and with different
generating sets of the same groups; the two are compared by the list of representatives and
orbit sizes (run_formats.sh).  Uses numpy/scipy only for the connected-component computation.

For each problem:
  * the targets are defined here again from the matrix definitions;
  * every generator is checked on truth tables: linear, invertible, and f o g in span(A + T)
    for every target f (A = affine functions, T = span of the targets);
  * for the groups small enough, the generated group is enumerated as a set of matrices and
    its order compared with the expected order;
  * planes span{l_a, l_b} of linear forms (a < b < a^b) are joined with their images
    span{l_a o g, l_b o g} under every generator; the orbits are the connected components.
Output: plane_orbits_<problem>.txt, lines "a b orbit_size", representative = least (a, b).

usage: orbits_formats.py <problem> [<problem> ...]
problems: mm223 mm124 mm124x mm133 mm133x sq22 comm22 sym22 (and mm123, mm222 for comparison
with plane_orbits_mm123.txt / plane_orbits.txt; written to out/fmt/py_plane_orbits_<name>.txt)
"""
import itertools
import sys

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def bits(x, k):
    return (x >> k) & 1


# ------------------------------------------------------------------ matrices over F2
def mat_mul(X, Y):
    return [[sum(X[i][l] & Y[l][j] for l in range(len(Y))) & 1 for j in range(len(Y[0]))] for i in range(len(X))]


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def transvections(d):
    """all I + E_ij, i != j: they generate SL_d(F2) = GL_d(F2)"""
    out = []
    for i in range(d):
        for j in range(d):
            if i != j:
                M = eye(d)
                M[i][j] = 1
                out.append(M)
    return out


def inverse(M):
    d = len(M)
    for e in itertools.product([0, 1], repeat=d * d):
        X = [list(e[i * d:(i + 1) * d]) for i in range(d)]
        if mat_mul(M, X) == eye(d):
            return X
    raise ValueError("singular")


def gl_order(d):
    o = 1
    for i in range(d):
        o *= (2 ** d - 2 ** i)
    return o


# ------------------------------------------------------------------ problems
def mm_format(p, m, q, boolean_extra):
    """A p x m at x[i*m+k], B m x q at x[p*m+k*q+j]; c_ij = sum_k a_ik b_kj"""
    n = p * m + m * q

    def split(x):
        A = [[bits(x, i * m + k) for k in range(m)] for i in range(p)]
        B = [[bits(x, p * m + k * q + j) for j in range(q)] for k in range(m)]
        return A, B

    def join(A, B):
        x = 0
        for i in range(p):
            for k in range(m):
                x |= A[i][k] << (i * m + k)
        for k in range(m):
            for j in range(q):
                x |= B[k][j] << (p * m + k * q + j)
        return x

    def target(i, j):
        return lambda x: sum(bits(x, i * m + k) & bits(x, p * m + k * q + j) for k in range(m)) & 1

    targets = [target(i, j) for i in range(p) for j in range(q)]
    gens = []
    # (A, B) -> (P A, B), (A Q^-1, Q B), (A, B R) with P, Q, R transvections
    for P in transvections(p):
        gens.append(lambda x, P=P: join(mat_mul(P, split(x)[0]), split(x)[1]))
    for Q in transvections(m):
        Qi = inverse(Q)
        gens.append(lambda x, Q=Q, Qi=Qi: join(mat_mul(split(x)[0], Qi), mat_mul(Q, split(x)[1])))
    for R in transvections(q):
        gens.append(lambda x, R=R: join(split(x)[0], mat_mul(split(x)[1], R)))
    order = gl_order(p) * gl_order(m) * gl_order(q)
    if p == m == q:
        tr = lambda X: [list(r) for r in zip(*X)]
        gens.append(lambda x: join(tr(split(x)[1]), tr(split(x)[0])))
        order *= 2
    if boolean_extra:
        # B -> B + D(a), column j of D(a) = S a with S symmetric: c_j gains a^T S a = sum_k S_kk a_k
        # (x*x = x, and the off-diagonal terms cancel in pairs).  Generators: every elementary S.
        assert p == 1
        for j in range(q):
            for k in range(m):
                for l in range(k, m):
                    def g(x, j=j, k=k, l=l):
                        A, B = split(x)
                        B = [r[:] for r in B]
                        B[k][j] ^= A[0][l]
                        if l != k:
                            B[l][j] ^= A[0][k]
                        return join(A, B)
                    gens.append(g)
        order = None  # not enumerated (too large)
    return n, targets, gens, order


def problem(name):
    if name in ("mm222", "mm123", "mm223", "mm124", "mm133", "mm124x", "mm133x"):
        p, m, q = {"mm222": (2, 2, 2), "mm123": (1, 2, 3), "mm223": (2, 2, 3), "mm124": (1, 2, 4),
                   "mm133": (1, 3, 3)}[name.rstrip("x")]
        return mm_format(p, m, q, name.endswith("x"))
    GL2 = [M for M in ([[a, b], [c, d]] for a, b, c, d in itertools.product([0, 1], repeat=4))
           if (M[0][0] & M[1][1]) ^ (M[0][1] & M[1][0])]
    m2 = lambda x, o: [[bits(x, o), bits(x, o + 1)], [bits(x, o + 2), bits(x, o + 3)]]
    p2 = lambda M, o: (M[0][0] << o) | (M[0][1] << (o + 1)) | (M[1][0] << (o + 2)) | (M[1][1] << (o + 3))
    tr = lambda M: [[M[0][0], M[1][0]], [M[0][1], M[1][1]]]
    if name == "sq22":
        def ent(x, i, j):
            A = m2(x, 0)
            return (A[i][0] & A[0][j]) ^ (A[i][1] & A[1][j])
        targets = [lambda x, i=i, j=j: ent(x, i, j) for (i, j) in ((0, 0), (0, 1), (1, 0))]
        gens = [lambda x, P=P, Pi=inverse(P): p2(mat_mul(mat_mul(P, m2(x, 0)), Pi), 0) for P in GL2]
        gens.append(lambda x: p2(tr(m2(x, 0)), 0))
        return 4, targets, gens, 12
    if name == "comm22":
        def ent(x, i, j):
            A, B = m2(x, 0), m2(x, 4)
            return (A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j]) ^ (B[i][0] & A[0][j]) ^ (B[i][1] & A[1][j])
        targets = [lambda x, i=i, j=j: ent(x, i, j) for (i, j) in ((0, 0), (0, 1), (1, 0))]
        gens = [lambda x, P=P, Pi=inverse(P): p2(mat_mul(mat_mul(P, m2(x, 0)), Pi), 0) | p2(mat_mul(mat_mul(P, m2(x, 4)), Pi), 4)
                for P in GL2]
        gens.append(lambda x: p2(tr(m2(x, 0)), 0) | p2(tr(m2(x, 4)), 4))
        # (A, B) -> (A + B, B) and (A, B) -> (B, A): [A+B, B] = [A, B], [B, A] = [A, B] in char 2
        gens.append(lambda x: (((x & 15) ^ (x >> 4)) & 15) | (x & 0xF0))
        gens.append(lambda x: ((x >> 4) & 15) | ((x & 15) << 4))
        # A -> A + l(x) I for the linear forms l = b11 and l = a21 ([I, B] = 0); invertible as l(I_A) = 0
        gens.append(lambda x: x ^ (bits(x, 4) * 0b1001))
        gens.append(lambda x: x ^ (bits(x, 2) * 0b1001))
        return 8, targets, gens, None
    if name == "sym22":
        s3 = lambda x, o: [[bits(x, o), bits(x, o + 1)], [bits(x, o + 1), bits(x, o + 2)]]
        def ps(M, o):
            assert M[0][1] == M[1][0]
            return (M[0][0] << o) | (M[0][1] << (o + 1)) | (M[1][1] << (o + 2))
        def ent(x, i, j):
            A, B = s3(x, 0), s3(x, 3)
            return (A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j])
        targets = [lambda x, i=i, j=j: ent(x, i, j) for i in range(2) for j in range(2)]
        gens = []
        for P in GL2:
            Pi = inverse(P)
            gens.append(lambda x, P=P, Pi=Pi: ps(mat_mul(mat_mul(P, s3(x, 0)), tr(P)), 0) | ps(mat_mul(mat_mul(tr(Pi), s3(x, 3)), Pi), 3))
        gens.append(lambda x: ((x >> 3) & 7) | ((x & 7) << 3))
        return 6, targets, gens, 12
    raise SystemExit("unknown problem " + name)


# ------------------------------------------------------------------ checks on truth tables
def truth_table(f, N):
    return sum(1 << x for x in range(N) if f(x))


def echelon(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return piv


def in_span(piv, v):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return False
        v ^= piv[h]
    return True


def check(name, n, targets, gens, order):
    N = 1 << n
    tts = [truth_table(f, N) for f in targets]
    aff = [(1 << N) - 1] + [truth_table(lambda x, k=k: bits(x, k), N) for k in range(n)]
    AT = echelon(aff + tts)
    assert len(AT) == n + 1 + len(tts), "targets not independent modulo the affine functions"
    cols = []
    for g in gens:
        c = [g(1 << k) for k in range(n)]
        img = [0] * N
        for x in range(1, N):  # linear: image of x is the XOR of the columns of its bits
            low = x & -x
            img[x] = img[x ^ low] ^ c[low.bit_length() - 1]
        assert all(img[x] == g(x) for x in range(N)), "generator not linear"
        assert len(set(img)) == N, "generator not invertible"
        for t in targets:
            assert in_span(AT, sum(1 << x for x in range(N) if t(img[x]))), "generator does not preserve A+T"
        cols.append(tuple(c))
    if order is not None:  # enumerate the generated group as column tuples
        def compose(c1, c2):  # (g1 o g2)(e_k) = g1(c2[k])
            out = []
            for v in c2:
                w = 0
                for k in range(n):
                    if (v >> k) & 1:
                        w ^= c1[k]
                out.append(w)
            return tuple(out)
        idt = tuple(1 << k for k in range(n))
        seen, stack = {idt}, [idt]
        while stack:
            h = stack.pop()
            for c in cols:
                e = compose(c, h)
                if e not in seen:
                    seen.add(e)
                    stack.append(e)
        assert len(seen) == order, f"group order {len(seen)} != expected {order}"
        print(f"{name}: generated group has the expected order {order}")
    return cols


def orbits(name, n, cols):
    L = 1 << n
    # action on linear forms: l -> l o g, coefficient k = parity(l & g(e_k))
    pc = np.array([bin(i).count("1") & 1 for i in range(L)], dtype=np.int64)
    lin = np.arange(L, dtype=np.int64)
    a_list, b_list = [], []
    for a in range(1, L):
        b = np.arange(a + 1, L, dtype=np.int64)
        b = b[(b ^ a) > b]
        a_list.append(np.full(len(b), a, dtype=np.int64))
        b_list.append(b)
    A = np.concatenate(a_list)
    B = np.concatenate(b_list)
    P = len(A)
    assert P == (L - 1) * (L - 2) // 6
    key = A * L + B  # sorted, since (a, b) is enumerated lexicographically
    rows, colsx = [], []
    for c in cols:
        T = np.zeros(L, dtype=np.int64)
        for k in range(n):
            T |= pc[lin & c[k]] << k
        a2, b2 = T[A], T[B]
        c2 = a2 ^ b2
        lo = np.minimum(np.minimum(a2, b2), c2)
        hi = np.maximum(np.maximum(a2, b2), c2)
        mid = a2 ^ b2 ^ c2 ^ lo ^ hi
        idx = np.searchsorted(key, lo * L + mid)
        assert np.all(key[idx] == lo * L + mid)
        rows.append(np.arange(P))
        colsx.append(idx)
    r = np.concatenate(rows)
    c = np.concatenate(colsx)
    g = coo_matrix((np.ones(len(r), dtype=np.int8), (r, c)), shape=(P, P)).tocsr()
    ncomp, lab = connected_components(g, directed=True, connection="weak")
    first = {}
    sizes = np.bincount(lab)
    for i in range(P):  # planes in lexicographic order: the first of each label is the least
        l = lab[i]
        if l not in first:
            first[l] = i
    reps = sorted(first.items(), key=lambda t: t[1])
    out = [(int(A[i]), int(B[i]), int(sizes[l])) for l, i in reps]
    assert sum(s for _, _, s in out) == P
    return out


if __name__ == "__main__":
    for name in sys.argv[1:]:
        n, targets, gens, order = problem(name)
        cols = check(name, n, targets, gens, order)
        res = orbits(name, n, cols)
        # mm123 / mm222 are only for comparison with the existing files, which are not overwritten
        fn = f"out/fmt/py_plane_orbits_{name}.txt" if name in ("mm123", "mm222") else f"plane_orbits_{name}.txt"
        with open(fn, "w") as f:
            for a, b, s in res:
                f.write(f"{a} {b} {s}\n")
        print(f"{name}: {len(res)} orbits; sizes {sorted(s for _, _, s in res)}; written to {fn}")
