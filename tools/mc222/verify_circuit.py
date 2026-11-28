#!/usr/bin/env python3
"""Independent check of a circuit file written by the search (or by hand).

Evaluates the straight-line program on every input in F2^n and compares each output with the
target function, which is recomputed here from its definition (not from the search code).

File format:  G <u-list> | <v-list>   (one line per AND gate, in order)
              O <name> <list>          (output = XOR of the listed generators)
Generator indices: 0 = constant 1, 1..n = inputs x0..x(n-1), n+1+i = AND gate i.
"""
import sys
from itertools import product


def targets(problem):
    if problem == "mm222":  # x = a11 a12 a21 a22 b11 b12 b21 b22
        def f(x):
            A = [[x[0], x[1]], [x[2], x[3]]]
            B = [[x[4], x[5]], [x[6], x[7]]]
            return {f"c{i+1}{j+1}": (A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j]) for i in range(2) for j in range(2)}
        return 8, f
    if problem == "mm221":
        def f(x):
            return {f"c{i+1}": (x[2*i] & x[4]) ^ (x[2*i+1] & x[5]) for i in range(2)}
        return 6, f
    if problem == "mm123":  # x = a1 a2 b11 b12 b13 b21 b22 b23: row vector (1x2) times 2x3 matrix
        def f(x):
            a = [x[0], x[1]]
            B = [[x[2], x[3], x[4]], [x[5], x[6], x[7]]]
            return {f"c{j+1}": (a[0] & B[0][j]) ^ (a[1] & B[1][j]) for j in range(3)}
        return 8, f
    if problem in ("mm223", "mm124", "mm133"):  # general <p,m,q> product, A p x m (row-major), then B m x q
        p, m, q = {"mm223": (2, 2, 3), "mm124": (1, 2, 4), "mm133": (1, 3, 3)}[problem]
        def f(x):
            A = [[x[i*m + k] for k in range(m)] for i in range(p)]
            B = [[x[p*m + k*q + j] for j in range(q)] for k in range(m)]
            out = {}
            for i in range(p):
                for j in range(q):
                    v = 0
                    for k in range(m):
                        v ^= A[i][k] & B[k][j]
                    out[f"c{i+1}{j+1}" if p > 1 else f"c{j+1}"] = v
            return out
        return p*m + m*q, f
    if problem == "sq22":  # A = [[x0,x1],[x2,x3]], outputs (A*A)_11, _12, _21 ; _22 = _11 + x0 + x3 is checked
        def f(x):
            A = [[x[0], x[1]], [x[2], x[3]]]
            S = [[(A[i][0] & A[0][j]) ^ (A[i][1] & A[1][j]) for j in range(2)] for i in range(2)]
            assert S[1][1] == S[0][0] ^ x[0] ^ x[3]
            return {"s11": S[0][0], "s12": S[0][1], "s21": S[1][0]}
        return 4, f
    if problem == "comm22":  # A = x0..x3, B = x4..x7 row-major; outputs (AB+BA)_11, _12, _21 ; _22 = _11 is checked
        def f(x):
            A = [[x[0], x[1]], [x[2], x[3]]]
            B = [[x[4], x[5]], [x[6], x[7]]]
            K = [[(A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j]) ^ (B[i][0] & A[0][j]) ^ (B[i][1] & A[1][j])
                  for j in range(2)] for i in range(2)]
            assert K[1][1] == K[0][0]
            return {"k11": K[0][0], "k12": K[0][1], "k21": K[1][0]}
        return 8, f
    if problem == "sym22":  # A = [[x0,x1],[x1,x2]], B = [[x3,x4],[x4,x5]]; the 4 entries of AB
        def f(x):
            A = [[x[0], x[1]], [x[1], x[2]]]
            B = [[x[3], x[4]], [x[4], x[5]]]
            return {f"c{i+1}{j+1}": (A[i][0] & B[0][j]) ^ (A[i][1] & B[1][j]) for i in range(2) for j in range(2)}
        return 6, f
    if problem in ("polymul2", "polymul3"):
        t = 2 if problem == "polymul2" else 3
        def f(x):
            a, b = x[:t], x[t:]
            out = {}
            for s in range(2*t - 1):
                v = 0
                for i in range(t):
                    if 0 <= s - i < t:
                        v ^= a[i] & b[s-i]
                out[f"c{s}"] = v
            return out
        return 2*t, f
    if problem == "f4":  # (a0 + a1 w)(b0 + b1 w), w^2 = w + 1
        def f(x):
            a0, a1, b0, b1 = x
            return {"c0": (a0 & b0) ^ (a1 & b1), "c1": (a0 & b1) ^ (a1 & b0) ^ (a1 & b1)}
        return 4, f
    raise SystemExit("unknown problem " + problem)


def main(path):
    lines = [l.split("#")[0].strip() for l in open(path)]
    head = open(path).readline()
    problem = head.split()[2]
    n, f = targets(problem)
    gates, outs = [], {}
    for l in lines:
        if not l:
            continue
        if l.startswith("G "):
            u, v = l[2:].split("|")
            gates.append(([int(t) for t in u.split()], [int(t) for t in v.split()]))
        elif l.startswith("O "):
            w = l.split()
            outs[w[1]] = [int(t) for t in w[2:]]
    for i, (u, v) in enumerate(gates):
        assert all(t < n + 1 + i for t in u + v), "gate uses a later gate"
    for x in product([0, 1], repeat=n):
        val = [1] + list(x)
        for u, v in gates:
            lu = 0
            for t in u:
                lu ^= val[t]
            lv = 0
            for t in v:
                lv ^= val[t]
            val.append(lu & lv)
        want = f(x)
        assert set(want) == set(outs), "output names differ"
        for name, lst in outs.items():
            got = 0
            for t in lst:
                got ^= val[t]
            assert got == want[name], f"mismatch at input {x} output {name}"
    print(f"OK: {path}: {problem}, {len(gates)} AND gates, all {2**n} inputs, {len(outs)} outputs correct")


if __name__ == "__main__":
    for p in sys.argv[1:]:
        main(p)
