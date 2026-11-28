#!/usr/bin/env python3
"""Find a sparse member of the GL_n(F2)-orbit of a space of quadratic forms (for display only).

usage: nice.py <n> <hex,hex,..> [tries]
Random hill-climbing over linear substitutions (transvections x_i -> x_i + x_j) and over the
choice of basis of the space; prints the sparsest basis found and the substitution-free
result as hex (same encoding as `mcq`: bit p of a form = coefficient of the p-th pair (i,j),
i<j, in lexicographic order).  The result is in the same orbit by construction.
"""
import random
import sys


def main():
    n = int(sys.argv[1])
    T = [int(h, 16) for h in sys.argv[2].split(",")]
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pidx = {p: t for t, p in enumerate(pairs)}

    def transv(f, i, j):
        # substitution x_i -> x_i + x_j : x_i x_k -> x_i x_k + x_j x_k
        g = f
        for k in range(n):
            if k != i and k != j and (f >> pidx[(min(i, k), max(i, k))]) & 1:
                g ^= 1 << pidx[(min(j, k), max(j, k))]
        return g

    def best_basis(sp):
        # greedy: all elements sorted by weight, pick independent ones
        el = [0]
        for x in sp:
            el += [e ^ x for e in el]
        el = sorted(set(el) - {0}, key=lambda x: (bin(x).count("1"), x))
        b, red = [], []
        for x in el:
            y = x
            for r in red:
                y = min(y, y ^ r)
            if y:
                red.append(y)
                b.append(x)
        return b

    def cost(b):
        return sum(bin(x).count("1") for x in b)

    rnd = random.Random(1)
    best = best_basis(T)
    for _ in range(tries):
        cur = best_basis(T)
        for _ in range(400):
            i, j = rnd.sample(range(n), 2)
            nxt = best_basis([transv(f, i, j) for f in cur])
            if cost(nxt) <= cost(cur) or rnd.random() < 0.05:
                cur = nxt
            if cost(cur) < cost(best):
                best = cur
    fm = lambda f: " + ".join(f"x{i}x{j}" for t, (i, j) in enumerate(pairs) if (f >> t) & 1)
    print("space", ",".join(f"{x:x}" for x in best), " monomials:", cost(best))
    for f in best:
        print("  ", fm(f))


if __name__ == "__main__":
    main()
