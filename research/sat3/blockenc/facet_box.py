#!/usr/bin/env python3
"""Checks for section 4 of block-encoding.md (pieces on the same variables).

(A) Box lemma.  Blocks B_1..B_K partition the variables; a box is prod_j A_j with
    A_j a set of assignments of block j.  If every member of a box is an independent
    set of the 3-graph H, then the set Z of variables that are 0 in the whole box
    meets every edge of H whose three vertices lie in three different blocks.
    Exhaustive over all boxes for 3 blocks of 2 variables; random boxes (grown
    greedily to maximal ones) for 3 and 4 blocks of 3 variables.

(B) Facet lemma.  A = solution set of a CSP in which every scope contains at most one
    of the variables p,q,r.  Then for every assignment y of the other variables the
    fibre of A over y is a subcube of {0,1}^{p,q,r}; if A has no point with
    p=q=r=1, the fibre lies in a facet x_v = 0.

(C) The parity example of section 4.4: u edges, u+1 constraints, each seeing p_i or q_i
    of every edge (selections 0 and the unit vectors), acceptance = the views of the
    points a in {p,q}^u of even parity.  The accepted set has no point with
    x_p = x_q = 1 on an edge (x_r is unconstrained) and has 2^(u-1) points in F.
Fixed seeds.
"""
import itertools, random

def independent(x, edges):
    return not any(all((x >> v) & 1 for v in e) for e in edges)

def box_lemma_exhaustive(rng, trials=40):
    n, blocks = 6, [(0, 1), (2, 3), (4, 5)]
    cross = [e for e in itertools.product(*blocks)]
    total = bad = 0
    subsets = [s for s in range(1, 16)]              # nonempty subsets of {0,1}^2
    for _ in range(trials):
        edges = [e for e in cross if rng.random() < 0.5]
        for a in subsets:
            for b in subsets:
                for c in subsets:
                    box = []
                    ok = True
                    for xa in range(4):
                        if not (a >> xa) & 1: continue
                        for xb in range(4):
                            if not (b >> xb) & 1: continue
                            for xc in range(4):
                                if not (c >> xc) & 1: continue
                                x = xa | (xb << 2) | (xc << 4)
                                if not independent(x, edges): ok = False; break
                                box.append(x)
                            if not ok: break
                        if not ok: break
                    if not ok: continue
                    total += 1
                    ones = 0
                    for x in box: ones |= x
                    if any(all((ones >> v) & 1 for v in e) for e in edges):
                        bad += 1
    return total, bad

def box_lemma_random(rng, K, b, trials=300):
    n = K * b
    blocks = [tuple(range(j * b, (j + 1) * b)) for j in range(K)]
    blk = {v: j for j, B in enumerate(blocks) for v in B}
    total = bad = 0
    for _ in range(trials):
        edges = set()
        while len(edges) < 2 * n:
            e = tuple(sorted(rng.sample(range(n), 3)))
            if len({blk[v] for v in e}) == 3: edges.add(e)
        edges = list(edges)
        # grow a box: start from a random independent point, add block-assignments greedily
        A = [set() for _ in range(K)]
        x0 = 0
        for v in rng.sample(range(n), n):
            if rng.random() < 0.4 and independent(x0 | (1 << v), edges): x0 |= 1 << v
        for j, B in enumerate(blocks):
            A[j].add(sum(((x0 >> v) & 1) << i for i, v in enumerate(B)))
        def box_ok():
            for combo in itertools.product(*A):
                x = 0
                for j, B in enumerate(blocks):
                    for i, v in enumerate(B):
                        x |= ((combo[j] >> i) & 1) << v
                if not independent(x, edges): return False
            return True
        cand = [(j, a) for j in range(K) for a in range(1 << b)]
        rng.shuffle(cand)
        for j, a in cand:
            if a in A[j]: continue
            A[j].add(a)
            if not box_ok(): A[j].discard(a)
        ones = 0
        for j, B in enumerate(blocks):
            for a in A[j]:
                for i, v in enumerate(B):
                    ones |= ((a >> i) & 1) << v
        total += 1
        if any(all((ones >> v) & 1 for v in e) for e in edges): bad += 1
    return total, bad

def facet_lemma(rng, trials=400):
    n = 8                                  # p,q,r = 0,1,2 ; five other variables
    checked = notcube = notfacet = fibres = nvalid = 0
    for trial in range(trials):
        scopes = []
        for _ in range(rng.randint(3, 7)):
            others = rng.sample(range(3, n), rng.randint(1, 4))
            sc = others + ([rng.randrange(3)] if rng.random() < 0.8 else [])
            scopes.append(tuple(sorted(sc)))
        acc = []
        for sc in scopes:
            acc.append({a for a in range(1 << len(sc)) if rng.random() < 0.8})
        def solve():
            return {x for x in range(1 << n)
                    if all(sum(((x >> v) & 1) << i for i, v in enumerate(sc)) in ac for sc, ac in zip(scopes, acc))}
        A = solve()
        if trial % 2 == 0:                 # repair: make the CSP valid (no point with p=q=r=1)
            touching = [k for k, sc in enumerate(scopes) if sc[0] < 3]
            while touching:
                full = [x for x in A if (x & 7) == 7]
                if not full: break
                x = rng.choice(full); k = rng.choice(touching)
                acc[k].discard(sum(((x >> v) & 1) << i for i, v in enumerate(scopes[k])))
                A = solve()
        valid = not any((x & 7) == 7 for x in A)
        nvalid += valid and bool(A)
        checked += 1
        for y in range(1 << (n - 3)):
            fib = [t for t in range(8) if (t | (y << 3)) in A]
            if not fib: continue
            fibres += 1
            proj = [{(t >> i) & 1 for t in fib} for i in range(3)]
            if len(fib) != len(proj[0]) * len(proj[1]) * len(proj[2]): notcube += 1
            if valid and not any(pr == {0} for pr in proj): notfacet += 1
    return checked, nvalid, fibres, notcube, notfacet

def parity_example(u):
    sels = [tuple(0 for _ in range(u))] + [tuple(1 if i == j else 0 for i in range(u)) for j in range(u)]
    T = [a for a in itertools.product((0, 1), repeat=u) if sum(a) % 2 == 0]
    hon = lambda a: tuple((0, 1) if ai == 0 else (1, 0) for ai in a)      # (x_p, x_q) of each edge
    view = lambda x, s: tuple(x[i][s[i]] for i in range(u))
    acc = [{view(hon(a), s) for a in T} for s in sels]
    bad = inF = 0
    for x in itertools.product(itertools.product((0, 1), repeat=2), repeat=u):
        if all(view(x, s) in ac for s, ac in zip(sels, acc)):
            bad += any(t == (1, 1) for t in x)
            inF += all(t in ((0, 1), (1, 0)) for t in x)
    return inF, bad

if __name__ == '__main__':
    rng = random.Random(7)
    bad = 0
    t, b = box_lemma_exhaustive(rng); bad += b
    print(f"(A) exhaustive, 3 blocks of 2: boxes inside I(H): {t}, boxes whose zero set misses a cross edge: {b}")
    for K, bb in ((3, 3), (4, 3)):
        t, b = box_lemma_random(rng, K, bb); bad += b
        print(f"(A) greedy maximal boxes, {K} blocks of {bb}: {t} boxes, violations: {b}")
    c, nv, f, nc, nf = facet_lemma(rng)
    print(f"(B) {c} random CSPs ({nv} valid and nonempty), {f} nonempty fibres: not a subcube: {nc}; "
          f"valid CSP but fibre not in a facet: {nf}")
    for u in (2, 3, 4, 5, 6):
        inF, b = parity_example(u); bad += b + (inF != 2 ** (u - 1))
        print(f"(C) parity example, u = {u}: {u + 1} constraints, accepted points in F: {inF}, accepted points with a full edge: {b}")
    print("PASS" if (bad == 0 and nc == 0 and nf == 0) else "FAIL")
