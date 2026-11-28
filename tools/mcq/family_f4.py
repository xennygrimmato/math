#!/usr/bin/env python3
"""The F_4 norm-gate family behind the counterexample, in 6 variables.

a = (x0, x2), c = (x4, x5), b = (x1, x3); alpha = a0 + a1 w, gamma = c0 + c1 w in F_4 (w^2 = w + 1),
alpha*gamma = q + p w with q = a0c0 + a1c1, p = a0c1 + a1c0 + a1c1 (3 AND gates).
For affine functions u, v the gate  G(u, v) = (u + p)(v + q)  has degree 4, and
G(u + lam, v + mu) + G(u, v) has degree <= 2 whenever (lam, mu) lies in
    L = span{(a0, a1), (a1, a0 + a1), (c0, c1), (c1, c0 + c1)}      (plus constants).
This script lists, for u = x3, v = x1, the quadratic forms Phi(lam, mu) = G(u+lam, v+mu) + G(u, v)
for every (lam, mu) in L, and for every subspace D of L calls `mcq mcq` on
T_D = span{q, p, Phi(d) : d in D}: general cost <= 3 + 1 + |a generating set|, versus MC_q.
"""
import itertools, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
MCQ = os.path.join(HERE, "target", "release", "mcq")
N = 6
PAIRS = [(i, j) for i in range(N) for j in range(i + 1, N)]

def anf(f):
    tt = [f(p) & 1 for p in range(1 << N)]
    for i in range(N):
        for p in range(1 << N):
            if (p >> i) & 1:
                tt[p] ^= tt[p ^ (1 << i)]
    return {p for p in range(1 << N) if tt[p]}

def qmask(f):
    a = anf(f)
    assert all(bin(p).count("1") <= 2 for p in a), "not quadratic"
    return sum(1 << t for t, (i, j) in enumerate(PAIRS) if ((1 << i) | (1 << j)) in a)

X = lambda p, i: (p >> i) & 1
q = lambda p: (X(p, 0) & X(p, 4)) ^ (X(p, 2) & X(p, 5))
pp = lambda p: (X(p, 0) & X(p, 5)) ^ (X(p, 2) & X(p, 4)) ^ (X(p, 2) & X(p, 5))
lin = lambda mask: (lambda p: bin(p & mask).count("1") & 1)
a0, a1, c0, c1 = 1 << 0, 1 << 2, 1 << 4, 1 << 5
BASIS = [(a0, a1), (a1, a0 | a1), (c0, c1), (c1, c0 | c1)]   # (lam, mu) as masks of linear forms
def G(lam, mu):
    return lambda p: (X(p, 3) ^ lin(lam)(p) ^ pp(p)) & (X(p, 1) ^ lin(mu)(p) ^ q(p))
def phi(lam, mu):
    return qmask(lambda p: G(lam, mu)(p) ^ G(0, 0)(p))
def fm(f):
    return "+".join(f"x{i}x{j}" for t, (i, j) in enumerate(PAIRS) if (f >> t) & 1)

Q, P = qmask(q), qmask(pp)
print("q =", fm(Q), "  p =", fm(P))
elems = {}
for coef in itertools.product([0, 1], repeat=4):
    lam = mu = 0
    for cbit, (l, m) in zip(coef, BASIS):
        if cbit:
            lam ^= l; mu ^= m
    elems[coef] = phi(lam, mu)
    if sum(coef) == 1:
        print("Phi", coef, "=", fm(elems[coef]))
def dim(vs):
    b = []
    for v in vs:
        for x in b:
            v = min(v, v ^ x)
        if v:
            b.append(v)
    return len(b)
print("| generators (lam,mu) used | dim T | gates of the general circuit (upper bound on MC) | MC_q | saving |")
print("|---|---|---|---|---|")
seen = set()
for r in range(1, 5):
    for sub in itertools.combinations([c for c in elems if any(c)], r):
        forms = [Q, P] + [elems[c] for c in sub]
        d = dim(forms)
        if d != 2 + r:
            continue
        # canonical key of the space
        b = []
        for v in forms:
            for x in b:
                v = min(v, v ^ x)
            if v:
                b.append(v)
        full = set([0])
        for v in b:
            full |= {e ^ v for e in full}
        key = tuple(sorted(full))
        if key in seen:
            continue
        seen.add(key)
        out = subprocess.run([MCQ, "mcq", str(N), ",".join(f"{x:x}" for x in forms)], capture_output=True, text=True).stdout
        mq = int(out.split("MC_q ")[1].split()[0])
        gates = 3 + 1 + r
        print(f"| {' '.join(''.join(map(str, c)) for c in sub)} | {d} | {gates} | {mq} | {mq - gates} |")
        sys.stdout.flush()
