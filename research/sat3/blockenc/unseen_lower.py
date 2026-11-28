#!/usr/bin/env python3
"""Lower bounds for the maxima of unseen_core.py by randomised greedy + exchange search.

Same definitions as unseen_core.py (modes F and all).  A set T is valid iff for every
point x with a full triple there is a selection s such that no member of T has the same
view as x under s.  Validity is hereditary, so greedy insertion is sound.  Fixed seed.
"""
import itertools, random, sys, time

PAT2 = [(0,1,1),(1,0,1),(1,1,0)]
GOOD = [p for p in itertools.product((0,1),repeat=3) if p!=(1,1,1)]
ALL8 = list(itertools.product((0,1),repeat=3))

def setup(u, mode):
    sels = list(itertools.product(range(3),repeat=u))
    pts = list(itertools.product(PAT2 if mode=='F' else GOOD, repeat=u))
    members = {}
    for i,p in enumerate(pts):
        for si,s in enumerate(sels):
            k=(si,tuple(p[j][s[j]] for j in range(u)))
            members[k]=members.get(k,0)|(1<<i)
    bad=[]
    for x in itertools.product(ALL8,repeat=u):
        if (1,1,1) not in x: continue
        bad.append(tuple(sorted({members.get((si,tuple(x[j][s[j]] for j in range(u))),0)
                                 for si,s in enumerate(sels)}, key=lambda m: bin(m).count('1'))))
    bad=list(set(bad))
    return pts,bad

def valid(T,bad):
    for masks in bad:
        for m in masks:
            if not (m & T): break
        else:
            return False
    return True

def search(u, mode, seconds, rng):
    pts,bad=setup(u,mode)
    n=len(pts); best=0; bestT=0; t0=time.time(); runs=0
    while time.time()-t0<seconds:
        runs+=1
        order=list(range(n)); rng.shuffle(order)
        T=0
        for i in order:
            if valid(T|(1<<i),bad): T|=1<<i
        # exchange: drop one member, try to insert two others
        improved=True
        while improved and time.time()-t0<seconds:
            improved=False
            mem=[i for i in range(n) if (T>>i)&1]; rng.shuffle(mem)
            for d in mem[:12]:
                T2=T&~(1<<d); add=[]
                cand=[i for i in range(n) if not (T2>>i)&1 and i!=d]; rng.shuffle(cand)
                for i in cand:
                    if valid(T2|(1<<i),bad):
                        T2|=1<<i; add.append(i)
                if len(add)>=2:
                    T=T2; improved=True; break
        c=bin(T).count('1')
        if c>best: best=c; bestT=T
    return best, n, runs, [pts[i] for i in range(n) if (bestT>>i)&1]

if __name__=='__main__':
    rng=random.Random(11)
    jobs = sys.argv[1:] or ['F:2:5','F:3:10','all:2:10','F:4:240','all:3:240']
    print("mode  u  lower bound  points  restarts")
    for job in jobs:
        mode,u,sec=job.split(':')
        b,n,runs,sol=search(int(u),mode,float(sec),rng)
        print(f"{mode:4s} {u:>2s} {b:8d} {n:9d} {runs:7d}",flush=True)
        if mode=='F':
            print("      example:",[''.join('pqr'[p.index(0)] for p in x) for x in sol])
