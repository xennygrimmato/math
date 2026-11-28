#!/usr/bin/env python3
"""Finite core of the 'unseen triples' question (block-encoding.md, section 4.4).

u disjoint triples e_i = {p_i,q_i,r_i}; a constraint sees at most ONE variable of
each triple (selection s in [3]^u; we take the permissive family: all 3^u selections,
each seeing one variable of every triple).  For a set T of points the tightest CSP
containing T accepts x iff for every selection s the view x∘s equals the view of a
member of T.  T is VALID if the accepted set contains no point with a full triple (111).

 mode F   : T inside F = {exactly two ones per triple} (3^u points); maximise |T|
 mode F-h : same, but validity only required against points all of whose triples
            are full or of weight two ("honest elsewhere"); an upper bound for mode F
 mode all : T inside ({0,1}^3 minus 111)^u (7^u points); maximise |T|
Exact maxima by MaxSAT (RC2).  Deterministic.
"""
import itertools, sys, time
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

PAT2 = [(0,1,1),(1,0,1),(1,1,0)]            # value a in {0,1,2} <-> the zero is at position a
GOOD = [p for p in itertools.product((0,1),repeat=3) if p!=(1,1,1)]
ALL8 = list(itertools.product((0,1),repeat=3))

def solve(u, mode, tmax=600):
    sels = list(itertools.product(range(3),repeat=u))
    if mode in ('F','F-h'):
        pts = list(itertools.product(PAT2,repeat=u))
    else:
        pts = list(itertools.product(GOOD,repeat=u))
    vid = {p:i+1 for i,p in enumerate(pts)}
    nv = len(pts)
    w = WCNF()
    # z[(s,view)] -> no member of T has this view under s
    members = {}
    for p in pts:
        for s in sels:
            members.setdefault((s,tuple(p[i][s[i]] for i in range(u))),[]).append(vid[p])
    zid = {}
    def z(s,v):
        nonlocal nv
        k=(s,v)
        if k not in zid:
            nv+=1; zid[k]=nv
            for t in members.get(k,[]):
                w.append([-nv,-t])
        return zid[k]
    if mode=='F-h':
        badpats=[PAT2+[(1,1,1)]]*u
    else:
        badpats=[ALL8]*u
    nbad=0
    for x in itertools.product(*badpats):
        if (1,1,1) not in x: continue
        nbad+=1
        w.append([z(s,tuple(x[i][s[i]] for i in range(u))) for s in sels])
    for p in pts:
        w.append([vid[p]],weight=1)
    t0=time.time()
    with RC2(w) as rc:
        m = rc.compute()
        best = sum(1 for p in pts if m[vid[p]-1]>0)
        sol = [p for p in pts if m[vid[p]-1]>0]
    return best, len(pts), nbad, time.time()-t0, sol

if __name__=='__main__':
    # usage: unseen_core.py mode:u [mode:u ...]   (default: the instances that finish in seconds)
    jobs = sys.argv[1:] or ['F-h:1','F-h:2','F-h:3','F:1','F:2','F:3','all:1','all:2']
    print("mode  u  max|T|  points  bad-points  ratio  seconds")
    for job in jobs:
        mode,u = job.split(':'); u=int(u)
        b,n,nb,t,sol = solve(u,mode)
        print(f"{mode:4s} {u:2d} {b:6d} {n:7d} {nb:8d}   {b/n:.4f}  {t:.1f}",flush=True)
        if mode in('F','F-h') and u<=4:
            print("      example:",[''.join('pqr'[p.index(0)] for p in x) for x in sol])
