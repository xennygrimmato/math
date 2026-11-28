#!/usr/bin/env python3
"""Structured families of quadratic maps in n <= 6 variables: MC_q and the test "MC <= MC_q - 1".

For each family the coordinate functions are built here from the definition (field or
polynomial arithmetic), reduced to their quadratic parts (affine terms are free), and a basis
of their span modulo affine functions is passed to
    mcq mcq <n> <forms>            (MC_q, with a witness)
    mcq search <n> <MC_q - 1> ...  (exhaustive search over all first gates; no induction
                                    hypothesis, no symmetry)
usage: families.py [path to mcq binary]
"""
import itertools
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MCQ = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "target", "release", "mcq")


def gf_mul(a, b, mod, k):
    r = 0
    for i in range(k):
        if (b >> i) & 1:
            r ^= a << i
    for i in range(2 * k - 2, k - 1, -1):
        if (r >> i) & 1:
            r ^= mod << (i - k)
    return r


def anf_of(f, n):
    """ANF (set of monomials as bit masks) of a Boolean function given as a callable on ints"""
    tt = [f(p) & 1 for p in range(1 << n)]
    for i in range(n):
        for p in range(1 << n):
            if (p >> i) & 1:
                tt[p] ^= tt[p ^ (1 << i)]
    return {p for p in range(1 << n) if tt[p]}


def forms_of(n, funcs):
    """quadratic parts of the functions as masks over lexicographic pairs; basis of their span"""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pm = {(1 << i) | (1 << j): t for t, (i, j) in enumerate(pairs)}
    out = []
    for f in funcs:
        a = anf_of(f, n)
        assert all(bin(p).count("1") <= 2 for p in a), "not quadratic"
        out.append(sum(1 << pm[p] for p in a if bin(p).count("1") == 2))
    basis = []
    for x in out:
        y = x
        for b in basis:
            y = min(y, y ^ b)
        if y:
            basis.append(y)
    return basis, pairs


def families():
    fam = []
    # multiplication in F_{2^k}, inputs a = x0..x(k-1), b = xk..x(2k-1)
    for k, mod in ((2, 0b111), (3, 0b1011)):
        n = 2 * k
        fam.append((f"multiplication in F_{2**k}", n,
                    [lambda p, t=t, k=k, mod=mod: gf_mul(p & ((1 << k) - 1), p >> k, mod, k) >> t for t in range(k)]))
    # polynomial multiplication s terms x t terms
    for s, t in ((2, 2), (2, 3), (3, 3), (2, 4)):
        n = s + t
        def coef(p, c, s=s, t=t):
            v = 0
            for i in range(s):
                if 0 <= c - i < t:
                    v ^= ((p >> i) & 1) & ((p >> (s + c - i)) & 1)
            return v
        fam.append((f"polynomial product {s} x {t} terms", n, [lambda p, c=c, coef=coef: coef(p, c) for c in range(s + t - 1)]))
    # power maps x -> x^(2^i + 1) on F_{2^k} (Gold functions; x^3 is "x times its square")
    mods = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
    for k in (3, 4, 5, 6):
        for i in (1, 2):
            if i == 2 and k < 5:
                continue
            def powmap(p, k=k, i=i):
                y = p
                for _ in range(i):
                    y = gf_mul(y, y, mods[k], k)
                return gf_mul(p, y, mods[k], k)
            fam.append((f"x -> x^{2**i + 1} on F_{2**k}", k, [lambda p, t=t, pw=powmap: pw(p) >> t for t in range(k)]))
    # matrix maps
    def sq22(p):
        a, b, c, d = [(p >> t) & 1 for t in range(4)]
        return [(a & a) ^ (b & c), (a & b) ^ (b & d), (c & a) ^ (d & c), (c & b) ^ (d & d)]
    fam.append(("2x2 matrix squaring A -> A^2", 4, [lambda p, t=t: sq22(p)[t] for t in range(4)]))
    def sym22(p):
        a = [[p & 1, (p >> 1) & 1], [(p >> 1) & 1, (p >> 2) & 1]]
        b = [[(p >> 3) & 1, (p >> 4) & 1], [(p >> 4) & 1, (p >> 5) & 1]]
        return [(a[i][0] & b[0][j]) ^ (a[i][1] & b[1][j]) for i in range(2) for j in range(2)]
    fam.append(("product of two symmetric 2x2 matrices", 6, [lambda p, t=t: sym22(p)[t] for t in range(4)]))
    def symsq33(p):
        # symmetric 3x3 matrix with entries x0..x5 = a00 a01 a02 a11 a12 a22; its square
        idx = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (1, 1): 3, (1, 2): 4, (2, 2): 5}
        a = [[(p >> idx[(min(i, j), max(i, j))]) & 1 for j in range(3)] for i in range(3)]
        return [a[i][0] & a[0][j] ^ a[i][1] & a[1][j] ^ a[i][2] & a[2][j] for i in range(3) for j in range(i, 3)]
    fam.append(("square of a symmetric 3x3 matrix", 6, [lambda p, t=t: symsq33(p)[t] for t in range(6)]))
    def mm221(p):
        return [((p >> (2 * i)) & (p >> 4) & 1) ^ ((p >> (2 * i + 1)) & (p >> 5) & 1) for i in range(2)]
    fam.append(("<2,2,1> matrix times vector", 6, [lambda p, t=t: mm221(p)[t] for t in range(2)]))
    def mm122(p):  # row (x0 x1) times 2x2 matrix (x2 x3 / x4 x5)
        return [((p & 1) & (p >> (2 + j))) ^ (((p >> 1) & 1) & (p >> (4 + j))) & 1 for j in range(2)]
    fam.append(("<1,2,2> row vector times matrix", 6, [lambda p, t=t: mm122(p)[t] & 1 for t in range(2)]))
    # all products with a common linear factor, and all pair products
    fam.append(("common factor: x0*x1, .., x0*x5", 6, [lambda p, t=t: (p & 1) & (p >> t) for t in range(1, 6)]))
    fam.append(("all pair products x_i x_j, n = 4", 4, [lambda p, i=i, j=j: (p >> i) & (p >> j) for i, j in itertools.combinations(range(4), 2)]))
    fam.append(("cyclic products x_i x_(i+1), n = 5 (chi)", 5, [lambda p, i=i: (p >> i) & (p >> ((i + 1) % 5)) for i in range(5)]))
    fam.append(("cyclic products x_i x_(i+1), n = 6", 6, [lambda p, i=i: (p >> i) & (p >> ((i + 1) % 6)) for i in range(6)]))
    # two disjoint F_4 multiplications cannot fit in 6 variables; F_4 multiplication plus an independent product can
    def f4plus(p):
        c = gf_mul(p & 3, (p >> 2) & 3, 0b111, 2)
        return [c & 1, c >> 1, (p >> 4) & (p >> 5) & 1]
    fam.append(("F_4 multiplication and an independent product x4*x5", 6, [lambda p, t=t: f4plus(p)[t] for t in range(3)]))
    return fam


def main():
    print("| family | n | m = dim mod affine | MC_q | circuit with MC_q - 1 gates? | states | conclusion |")
    print("|---|---|---|---|---|---|---|")
    for name, n, funcs in families():
        funcs = [lambda p, f=f: f(p) & 1 for f in funcs]
        basis, pairs = forms_of(n, funcs)
        m = len(basis)
        hexs = ",".join(f"{x:x}" for x in basis)
        out = subprocess.run([MCQ, "mcq", str(n), hexs], capture_output=True, text=True).stdout
        q = int(out.split("MC_q ")[1].split()[0])
        if q == m:
            print(f"| {name} | {n} | {m} | {q} | impossible (dimension) | - | MC = MC_q = {q} |")
            continue
        spec = ";".join("+".join(f"x{i}x{j}" for t, (i, j) in enumerate(pairs) if (x >> t) & 1) for x in basis)
        res = subprocess.run([MCQ, "search", str(n), str(q - 1), spec, "--threads", "2"], capture_output=True, text=True).stdout
        states = res.split("states=")[1].split()[0]
        if "# RESULT: no circuit" in res:
            print(f"| {name} | {n} | {m} | {q} | no | {states} | MC = MC_q = {q} |")
        else:
            print(f"| {name} | {n} | {m} | {q} | **FOUND** | {states} | COUNTEREXAMPLE, see output |")
            print(res)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
