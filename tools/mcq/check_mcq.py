#!/usr/bin/env python3
"""Second, independent implementation of MC_q and of the restriction lower bound.

Reads the TSV files written by `mcq scan` / `mcq scan6` (columns n, m, idx, space, orbit_size,
MCq, LB, ...) and recomputes the columns MCq and LB for every row.

Method (different from the Rust code in src/forms.rs):
  * rank <= 2 is decided by the Plucker relations c_ij c_kl + c_ik c_jl + c_il c_jk = 0,
    not by Gaussian elimination on the alternating matrix;
  * MC_q(T) = min dim W over spaces W >= T that are spanned by their elements of rank 2.
    For h = 0, 1, 2, .. ALL h-dimensional subspaces H of a fixed complement of T are
    enumerated (as reduced echelon matrices) and W = T + H is tested.  (The Rust code instead
    enumerates sets of h forms of rank 2.)
  * the restriction of T to the hyperplane ker L uses a different basis of ker L
    (pivot = highest set bit of L); MC_q does not depend on the basis.
  * LB(T) = max(dim T, 1 + min over planes P of linear forms of max_{L in P, L != 0} MC_q(T|ker L)).

usage: check_mcq.py [--workers w] [--sample k] file.tsv ...
exit status 0 iff every recomputed value agrees.
"""
import sys
from functools import lru_cache
from multiprocessing import Pool

import numpy as np
from numba import njit


def pair_list(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


@lru_cache(None)
def dec_table(n):
    """dec[f] = True iff the form f has rank <= 2 (Plucker relations)"""
    pairs = pair_list(n)
    pidx = {p: t for t, p in enumerate(pairs)}
    npairs = len(pairs)
    f = np.arange(1 << npairs, dtype=np.int64)
    bad = np.zeros(1 << npairs, dtype=np.bool_)
    c = lambda i, j: (f >> pidx[(i, j)]) & 1
    for a in range(n):
        for b in range(a + 1, n):
            for cc in range(b + 1, n):
                for d in range(cc + 1, n):
                    bad |= ((c(a, b) & c(cc, d)) ^ (c(a, cc) & c(b, d)) ^ (c(a, d) & c(b, cc))).astype(np.bool_)
    return ~bad


def rref(vs):
    """reduced echelon basis, pivot = highest bit, decreasing"""
    b = []
    for x in vs:
        for y in b:
            if (x >> (y.bit_length() - 1)) & 1:
                x ^= y
        if x:
            hb = x.bit_length() - 1
            b = [y ^ x if (y >> hb) & 1 else y for y in b]
            b.append(x)
    return tuple(sorted(b, reverse=True))


@njit(cache=True)
def exists_w(telems, dep, c, h, dec, target):
    """Is there an h-dim subspace H of F2^c (deposited into the complement of T through dep) such
    that T + H is spanned by its decomposable elements?  telems = all elements of T."""
    nt = len(telems)
    if h == 0:
        piv = np.zeros(32, dtype=np.int64)
        return span_ok(telems, dec, piv, target)
    # enumerate reduced echelon h x c matrices: pivots p[0] > p[1] > .. > p[h-1]
    p = np.zeros(h, dtype=np.int64)
    free = np.zeros(h, dtype=np.int64)
    sub = np.zeros(h, dtype=np.int64)
    welems = np.zeros(nt << h, dtype=np.int64)
    piv = np.zeros(32, dtype=np.int64)
    # iterate over pivot sets with a simple odometer over combinations
    for i in range(h):
        p[i] = h - 1 - i
    while True:
        for i in range(h):
            fm = (1 << p[i]) - 1
            for j in range(i + 1, h):
                fm &= ~(1 << p[j])
            free[i] = fm
            sub[i] = fm
        while True:
            # build W = T + H
            for t in range(nt):
                welems[t] = telems[t]
            size = nt
            for i in range(h):
                row = dep[(1 << p[i]) | sub[i]]
                for t in range(size):
                    welems[size + t] = welems[t] ^ row
                size *= 2
            if span_ok(welems, dec, piv, target):
                return True
            # next assignment of free bits
            i = h - 1
            while i >= 0:
                if sub[i] == 0:
                    sub[i] = free[i]
                    i -= 1
                else:
                    sub[i] = (sub[i] - 1) & free[i]
                    break
            if i < 0:
                break
        # next pivot combination (decreasing sequence in 0..c-1)
        i = h - 1
        while i >= 0:
            lim = c - 1 if i == 0 else p[i - 1] - 1
            if p[i] < lim:
                p[i] += 1
                for j in range(i + 1, h):
                    p[j] = h - 1 - j
                break
            i -= 1
        if i < 0:
            return False


@njit(cache=True)
def span_ok(elems, dec, piv, target):
    """do the nonzero decomposable vectors among elems span a space of dimension >= target?
    piv[b] holds the basis vector whose highest set bit is b (0 if none)."""
    for b in range(32):
        piv[b] = 0
    d = 0
    for x0 in elems:
        x = x0
        if x == 0 or not dec[x]:
            continue
        while x:
            hb = 0
            t = x
            while t > 1:
                t >>= 1
                hb += 1
            if piv[hb] == 0:
                piv[hb] = x
                d += 1
                if d >= target:
                    return True
                break
            x ^= piv[hb]
    return d >= target


_memo = {}


def mcq(n, T):
    T = rref(T)
    m = len(T)
    if m == 0:
        return 0
    key = (n, T)
    if key in _memo:
        return _memo[key]
    npairs = n * (n - 1) // 2
    dec = dec_table(n)
    telems = [0]
    for x in T:
        telems += [e ^ x for e in telems]
    telems = np.array(telems, dtype=np.int64)
    pivs = {x.bit_length() - 1 for x in T}
    freepos = [q for q in range(npairs) if q not in pivs]
    c = len(freepos)
    dep = np.zeros(1 << c, dtype=np.int64)
    for s in range(1 << c):
        v = 0
        for b, q in enumerate(freepos):
            if (s >> b) & 1:
                v |= 1 << q
        dep[s] = v
    h = 0
    while not exists_w(telems, dep, c, h, dec, m + h):
        h += 1
        assert h <= c
    _memo[key] = m + h
    return m + h


def restrict(n, T, L):
    """the forms of T restricted to ker L, in coordinates of a basis of ker L"""
    pairs = pair_list(n)
    sub = pair_list(n - 1)
    p = L.bit_length() - 1
    basis = [(1 << i) | ((1 << p) if (L >> i) & 1 else 0) for i in range(n) if i != p]
    out = []
    for f in T:
        g = 0
        for q, (a, b) in enumerate(sub):
            v = 0
            for t, (i, j) in enumerate(pairs):
                if (f >> t) & 1:
                    v ^= ((basis[a] >> i) & (basis[b] >> j) & 1) ^ ((basis[a] >> j) & (basis[b] >> i) & 1)
            if v:
                g |= 1 << q
        out.append(g)
    return rref(out)


def lower_bound(n, T):
    T = rref(T)
    r = [0] * (1 << n)
    for L in range(1, 1 << n):
        r[L] = mcq(n - 1, restrict(n, T, L))
    best = min(max(r[a], r[b], r[a ^ b]) for a in range(1, 1 << n) for b in range(a + 1, 1 << n) if a ^ b > b)
    return max(len(T), 1 + best)


def job(line):
    w = line.split("\t")
    n, m = int(w[0]), int(w[1])
    T = [int(x, 16) for x in w[3].split(",")]
    assert len(rref(T)) == m
    q, lb = mcq(n, T), lower_bound(n, T)
    return (line, q == int(w[5]), lb == int(w[6]), q, lb)


if __name__ == "__main__":
    args = sys.argv[1:]
    workers = 1
    sample = 0
    if "--workers" in args:
        i = args.index("--workers")
        workers = int(args[i + 1])
        del args[i:i + 2]
    if "--sample" in args:
        i = args.index("--sample")
        sample = int(args[i + 1])
        del args[i:i + 2]
    bad = 0
    for path in args:
        lines = [l.rstrip("\n") for l in open(path) if l[0].isdigit()]
        if sample:
            lines = lines[::max(1, len(lines) // sample)]
        if workers > 1:
            with Pool(workers) as pool:
                res = pool.map(job, lines, chunksize=16)
        else:
            res = [job(l) for l in lines]
        nq = sum(1 for r in res if not r[1])
        nl = sum(1 for r in res if not r[2])
        for r in res:
            if not (r[1] and r[2]):
                print("MISMATCH:", r[0], "recomputed MCq, LB =", r[3], r[4])
        hist = {}
        for r in res:
            hist[(r[3], r[4])] = hist.get((r[3], r[4]), 0) + 1
        print(f"{path}: {len(res)} rows, MCq mismatches {nq}, LB mismatches {nl}; (MCq, LB) histogram {sorted(hist.items())}")
        bad += nq + nl
    print("ALL AGREE" if bad == 0 else "DISAGREEMENT")
    sys.exit(1 if bad else 0)
