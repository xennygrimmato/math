#!/usr/bin/env python3
"""Numbers for block-encoding.md.  Deterministic; log = log2.

(1) Lemma Sp: the least c for which the union bound shows that w.h.p. no set S of at
    most n^(1-gamma) variables contains c|S| clauses of a random 3-CNF hypergraph with
    m = Dn clauses (c -> 1/2), and the least c' for 'at least two variables of the
    clause in S' (c' -> 1).  Consequence: any cover of the clauses by scopes of size
    <= n^(1-gamma) has total size >= m/c.
(2) Cost per variable of the encodings of section 3, in edges of a tensor network.
(3) Proposition B1 (pieces that are boxes): lower bound on (log N)/n, against the
    budget 1/sqrt(log n) and against the first-moment bound on log|I(H)|/n.
(4) Item 4: exponents of the corollaries for several values of the constant H.
"""
from math import log2, e, sqrt, log

def least_c(logn, D, gamma, kind):
    rho_log = -gamma * logn                       # log2(v/n) at v = n^(1-gamma)
    def logB(c):
        if kind == 'inside':                      # (e n/v) (e D v^2/(c n^2))^c
            return log2(e) - rho_log + c * (log2(e * D / c) + 2 * rho_log)
        else:                                     # (e n/v) (3 e D v/(c n))^c
            return log2(e) - rho_log + c * (log2(3 * e * D / c) + rho_log)
    lo, hi = (0.5, 1e6) if kind == 'inside' else (1.0, 1e6)
    # logB is decreasing in c in the relevant range; bisection for logB(c) = -1
    for _ in range(200):
        mid = (lo + hi) / 2
        if logB(mid) <= -1: hi = mid
        else: lo = mid
    return hi

def table1():
    print("(1) Lemma Sp, gamma = 0.1 (scopes of size <= n^0.9)")
    print("  log2 n        D       c (3 inside)   incidences/clause >= 1/c    c' (>=2 inside)")
    for logn in (64, 256, 1024, 4096, 65536, 10**6):
        for Dname, D in (("8", 8.0), ("log n", float(logn)), ("log^2 n", float(logn) ** 2)):
            c = least_c(logn, D, 0.1, 'inside'); c2 = least_c(logn, D, 0.1, 'shadow')
            print(f"  {logn:7d}  {Dname:>8s}   {c:10.4f}   {1/c:10.4f}                 {c2:10.4f}")
    print("  (the trivial cover has 3 incidences per clause; hypertree covers have 2 + o(1))")

def table2():
    print("\n(2) edges per variable (n = 2^1024, arity bound n^0.9); exponent = edges/sqrt(log n)")
    logn = 1024.0
    eng = 1 / sqrt(logn)
    print("        D    clause vertices   FI lower bound   marks (order)   block triples (b=n^0.9/3)   per-var exponent of the first three")
    for Dname, D in (("log^(1/4) n", logn ** 0.25), ("sqrt(log n)", sqrt(logn)), ("log n", logn), ("log^2 n", logn ** 2)):
        c = least_c(logn, D, 0.1, 'inside')
        cl, fi, mk = 3 * D, D / c, log2(2 * D)
        print(f"  {Dname:>12s}  {cl:12.1f}  {fi:14.1f}  {mk:12.1f}        2^{0.2*logn + log2(9):.0f}"
              f"                  {cl*eng:.2f} / {fi*eng:.2f} / {mk*eng:.2f}")
    print("  full information on block triples costs 3b(n/b)^3/n = 3(n/b)^2 per variable: O(1) only for b = Omega(n)")

def Hbin(x):
    return 0.0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)

def table3():
    print("\n(3) Proposition B1: pieces that are boxes (density-1 circuit-CSPs on the same variables)")
    print("        D   lower bound on (log N)/n   first-moment bound on log|I(H)|/n   N exceeds 2^(n/sqrt(log n)) once log n >")
    tau, delta, cp = 1 / 8, 0.5, 1.0
    for D in (500, 2000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8):
        theta = 1 / (4 * sqrt(D))
        a1 = (cp / ((1 - delta) * D)) ** (1 / 3)
        ok = D * a1 * a1 * delta * delta > 2 * log(e / a1)        # validity of the Chernoff step
        lb = theta * ((1 - tau) * log2((1 - tau) / (e * a1)) - tau * log2(e / tau))
        ub = max(Hbin(b) - D * b ** 3 * log2(e) for b in [i / 10 ** 5 for i in range(1, 30000)])
        lim = (1 / lb) ** 2 if lb > 0 else float('nan')
        print(f"  {D:9d}   {lb:12.5f}{'' if ok else '*'}            {ub:12.5f}                       {lim:14.0f}")
    print("  (* = D too small for the Chernoff step with delta = 1/2; the statement is for D >= D_0)")

def table4():
    print("\n(4) item 4: contracting => NTIME[t] in DTIME[2^(t^(1-d))]")
    print("      H    via Theorem 3 + R(b): d < 187/(5H+187)    via Cor. 2.2 + R(a): d < 187/(H+187)")
    for H in (272, 288, 400, 1024):
        print(f"  {H:5d}        {187/(5*H+187):.4f}                              {187/(H+187):.4f}")
    print("  exponents (H = 272): (t log t)^(1-0.1209) and (t log^2 t)^(272/459) = (t log^2 t)^0.5926")

if __name__ == '__main__':
    table1(); table2(); table3(); table4()
