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
BASE = [0, 0]   # extra linear forms (masks) added to the base (x3, x1)
def G(lam, mu):
    return lambda p: (X(p, 3) ^ lin(lam ^ BASE[0])(p) ^ pp(p)) & (X(p, 1) ^ lin(mu ^ BASE[1])(p) ^ q(p))
def phi(lam, mu):
    return qmask(lambda p: G(lam, mu)(p) ^ G(0, 0)(p))
def fm(f):
    return "+".join(f"x{i}x{j}" for t, (i, j) in enumerate(PAIRS) if (f >> t) & 1)

def table(maxr, verbose):
    Q, P = qmask(q), qmask(pp)
    elems = {}
    for coef in itertools.product([0, 1], repeat=4):
        lam = mu = 0
        for cbit, (l, m) in zip(coef, BASIS):
            if cbit:
                lam ^= l; mu ^= m
        elems[coef] = phi(lam, mu)
    stats = {}
    seen = set()
    for r in range(1, maxr + 1):
        for sub in itertools.combinations([c for c in elems if any(c)], r):
            forms = [Q, P] + [elems[c] for c in sub]
            b = []
            for v in forms:
                for x in b:
                    v = min(v, v ^ x)
                if v:
                    b.append(v)
            if len(b) != 2 + r:
                continue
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
            stats[(2 + r, gates, mq)] = stats.get((2 + r, gates, mq), 0) + 1
            if verbose or mq > gates:
                print(f"| {' '.join(''.join(map(str, c)) for c in sub)} | {2 + r} | {gates} | {mq} | {mq - gates} |" + ("  <-- saving: " + ",".join(f"{x:x}" for x in forms) if mq > gates else ""))
                sys.stdout.flush()
    return stats


def bonus_census(allb, L):
    """T = span{q, p, F1 + e1*r, F2 + e2*r}: F_i = differences of two gates (x3+rho+lam_i+p)(x1+sigma+mu_i+q)
    and the base gate, r = the "bonus" rank-2 form of a 3-product computation of (q, p), i.e. a
    rank-2 form r such that span{q, p, r} is spanned by rank-2 forms.  6 gates in all."""
    Q, P = qmask(q), qmask(pp)
    def rank2(f):   # Plucker test
        g = lambda i, j: (f >> PAIRS.index((i, j))) & 1
        if f == 0:
            return False
        for a, b, c, d in itertools.combinations(range(N), 4):
            if (g(a, b) & g(c, d)) ^ (g(a, c) & g(b, d)) ^ (g(a, d) & g(b, c)):
                return False
        return True
    R = [f for f in range(1, 1 << 15) if rank2(f)]
    assert len(R) == 651
    Rs = set(R)
    bonus = {}
    for r in R:
        el = [r ^ a for a in (0, Q, P, Q ^ P)]
        both = [x for x in (Q, P, Q ^ P)]
        # span{q,p,r} spanned by rank-2 forms: need three independent rank-2 elements
        r2 = [x for x in el + both if x in Rs]
        b = []
        for v in r2:
            for x in b:
                v = min(v, v ^ x)
            if v:
                b.append(v)
        if len(b) == 3:
            bonus[min(el)] = r
    print(f"bonus forms r (cosets of span(q,p) giving a 3-product computation of q, p): {len(bonus)}")
    found = {}
    tested = 0
    Lbasis = [l for l in L if l != (0, 0)]
    for rho, sig in allb:
        BASE[0], BASE[1] = rho, sig
        F = {l: phi(l[0], l[1]) for l in Lbasis}
        for l1, l2 in itertools.combinations(Lbasis, 2):
            for r in bonus.values():
                for e1, e2 in ((0, 1), (1, 0), (1, 1)):
                    forms = [Q, P, F[l1] ^ (r if e1 else 0), F[l2] ^ (r if e2 else 0)]
                    b = []
                    for v in forms:
                        for x in b:
                            v = min(v, v ^ x)
                        if v:
                            b.append(v)
                    if len(b) != 4:
                        continue
                    full = set([0])
                    for v in b:
                        full |= {e ^ v for e in full}
                    key = tuple(sorted(full))
                    if key in found:
                        continue
                    tested += 1
                    # quick filter: MC_q <= 6 iff some T + <r1, r2> is spanned by rank-2 forms; use the binary
                    out = subprocess.run([MCQ, "mcq", str(N), ",".join(f"{x:x}" for x in forms)], capture_output=True, text=True).stdout
                    found[key] = int(out.split("MC_q ")[1].split()[0])
    import collections
    print("distinct 4-dimensional spaces in the family:", tested, " MC_q histogram:", sorted(collections.Counter(found.values()).items()))
    print("spaces with MC_q = 7 (each has a 6-gate circuit by construction, so MC < MC_q):", sum(1 for v in found.values() if v >= 7))
    ex = [k for k, v in found.items() if v >= 7][:5]
    for k in ex:
        b = []
        for v in k:
            w = v
            for x in b:
                w = min(w, w ^ x)
            if w:
                b.append(v)
        print("   example:", ",".join(f"{x:x}" for x in b[:4]))


if __name__ == "__main__":
    Q, P = qmask(q), qmask(pp)
    print("q =", fm(Q), "  p =", fm(P))
    if "--bases" in sys.argv:
        # all bases (x3 + rho, x1 + sigma), rho, sigma in span(x0, x2, x4, x5), up to shifts by L; pairs of shifts only
        L = set()
        for coef in itertools.product([0, 1], repeat=4):
            lam = mu = 0
            for cbit, (l, m) in zip(coef, BASIS):
                if cbit:
                    lam ^= l; mu ^= m
            L.add((lam, mu))
        vars4 = [a0, a1, c0, c1]
        allb = []
        for cr in itertools.product([0, 1], repeat=4):
            for cs in itertools.product([0, 1], repeat=4):
                rho = 0; sig = 0
                for bit, v in zip(cr, vars4):
                    if bit: rho ^= v
                for bit, v in zip(cs, vars4):
                    if bit: sig ^= v
                allb.append((rho, sig))
        if "--bonus" in sys.argv:
            bonus_census(allb, L)
            sys.exit(0)
        done = set()
        print("| base shift (rho, sigma) as masks | (dim T, gates, MC_q) -> number of spaces |")
        print("|---|---|")
        for rho, sig in allb:
            if (rho, sig) in done:
                continue
            for lam, mu in L:
                done.add((rho ^ lam, sig ^ mu))
            BASE[0], BASE[1] = rho, sig
            st = table(2, False)
            print(f"| ({rho:#x}, {sig:#x}) | {sorted(st.items())} |")
            sys.stdout.flush()
    else:
        print("| shifts (lam,mu) used, as coefficient vectors over the basis of L | dim T | gates of the general circuit (upper bound on MC) | MC_q | saving |")
        print("|---|---|---|---|---|")
        table(4, True)
