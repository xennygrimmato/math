#!/usr/bin/env python3
"""Exhaustive check of Lemma C (critical sets) of block-encoding.md, section 2.

Lemma C.  Let f_1..f_r be functions on scopes S_1..S_r with prod_j f_j(x|S_j) = [x in SAT]
for all x.  If alpha is not in SAT and alpha with variable w flipped is in SAT for every
w in W, then some scope contains W.

A product representation on given scopes exists iff SAT equals its closure
  cl(SAT) = { x : x|S_j in proj_{S_j}(SAT) for all j }
(the tightest 0/1 constraints; for ring-valued f_j the zero pattern is what matters).
We enumerate all critical pairs (alpha, W) with |W| = 3 and test the implication
  cl(SAT) == SAT  ==>  every critical W lies in a scope
on random negative-monotone 3-CNFs, random signed 3-CNFs, and small Example-H
formulas, with scope families that are (a) covers of the clause triples,
(b) covers with one clause's scope broken, (c) random.  Fixed seeds.
"""
import itertools, random

def sat_set(n, clauses):
    """clauses: list of tuples of literals (var, sign); sign 1 = positive."""
    S = set()
    for x in range(1 << n):
        ok = True
        for cl in clauses:
            if not any(((x >> v) & 1) == s for v, s in cl):
                ok = False; break
        if ok: S.add(x)
    return S

def closure_equals(n, SAT, scopes):
    projs = []
    for sc in scopes:
        mask = sum(1 << v for v in sc)
        projs.append((mask, {x & mask for x in SAT}))
    for x in range(1 << n):
        if x in SAT: continue
        if all((x & mask) in P for mask, P in projs):
            return False
    return True

def critical_triples(n, SAT):
    crit = set()
    for a in range(1 << n):
        if a in SAT: continue
        good = [w for w in range(n) if (a ^ (1 << w)) in SAT]
        for W in itertools.combinations(good, 3):
            crit.add(W)
    return crit

def neg_monotone(n, m, rng):
    tri = set()
    while len(tri) < m:
        tri.add(tuple(sorted(rng.sample(range(n), 3))))
    return [tuple((v, 0) for v in t) for t in tri]

def signed(n, m, rng):
    out = []
    for _ in range(m):
        t = rng.sample(range(n), 3)
        out.append(tuple((v, rng.randint(0, 1)) for v in t))
    return out

def example_h(g, ny, delta, rng):
    """g guards (variables 0..g-1), ny other variables; clause (x_i or u or w)."""
    out = []
    for i in range(g):
        for _ in range(delta):
            a, b = rng.sample(range(g, g + ny), 2)
            out.append(((i, 1), (a, rng.randint(0, 1)), (b, rng.randint(0, 1))))
    return out

def scope_families(n, clauses, rng):
    tri = [tuple(sorted(v for v, _ in cl)) for cl in clauses]
    # (a) cover: merge clause triples greedily into scopes of size <= 6
    scopes, cur = [], set()
    for t in tri:
        if len(cur | set(t)) > 6:
            scopes.append(tuple(sorted(cur))); cur = set()
        cur |= set(t)
    if cur: scopes.append(tuple(sorted(cur)))
    yield 'cover', scopes
    # (b) broken: replace the triple of one clause by its three pairs, other clauses alone
    k = rng.randrange(len(tri))
    sc = [t for i, t in enumerate(tri) if i != k and t != tri[k]]
    sc += list(itertools.combinations(tri[k], 2))
    yield 'broken', sc
    # (c) random scopes
    sc = [tuple(sorted(rng.sample(range(n), rng.randint(2, 5)))) for _ in range(rng.randint(3, 9))]
    yield 'random', sc

def main():
    rng = random.Random(20261128)
    stats = {}
    viol = 0
    for trial in range(1500):
        kind = trial % 3
        if kind == 0:
            n = rng.randint(7, 10); cl = neg_monotone(n, rng.randint(3, 2 * n), rng); name = 'neg-monotone'
        elif kind == 1:
            n = rng.randint(7, 10); cl = signed(n, rng.randint(3, 3 * n), rng); name = 'signed'
        else:
            g = rng.randint(2, 4); ny = rng.randint(4, 6); n = g + ny
            cl = example_h(g, ny, rng.randint(1, 3), rng); name = 'example-H'
        SAT = sat_set(n, cl)
        crit = critical_triples(n, SAT)
        clause_tri = {tuple(sorted(v for v, _ in c)) for c in cl}
        for fam, scopes in scope_families(n, cl, rng):
            eq = closure_equals(n, SAT, scopes)
            covered = all(any(set(W) <= set(s) for s in scopes) for W in crit)
            key = (name, fam)
            st = stats.setdefault(key, [0, 0, 0, 0, 0])
            st[0] += 1
            st[1] += eq
            st[2] += covered
            st[3] += len(crit & clause_tri)
            st[4] += len(clause_tri)
            if eq and not covered:
                viol += 1
    print("family        scopes   instances  closure=SAT  all-critical-covered  critical-clause-triples/clause-triples")
    for (name, fam), st in sorted(stats.items()):
        print(f"{name:13s} {fam:7s} {st[0]:9d} {st[1]:12d} {st[2]:21d}   {st[3]}/{st[4]}")
    print("violations of Lemma C (closure=SAT but an uncovered critical triple):", viol)
    print("PASS" if viol == 0 else "FAIL")

if __name__ == '__main__':
    main()
