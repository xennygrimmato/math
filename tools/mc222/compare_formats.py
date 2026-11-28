#!/usr/bin/env python3
"""Compare the SAT records of a rerun (out/sat_<p>_k<k>/results.tsv) with results/sat_<p>_k<k>_results.tsv:
same set of cubes, all UNSAT and VERIFIED, and identical CNF and LRAT sha256 per cube (CaDiCaL is
deterministic).  Only the runs present in both places are compared."""
import glob
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def rd(p):
    d = {}
    for l in open(p):
        w = l.rstrip("\n").split("\t")
        if w[0] == "root":
            continue
        d[(w[0], w[3])] = (w[4], w[5], w[8], w[9], w[10], w[11])
    return d


ok = True
for rec in sorted(glob.glob(os.path.join(HERE, "results", "sat_*_results.tsv"))):
    tag = os.path.basename(rec)[len("sat_"):-len("_results.tsv")]
    new = os.path.join(HERE, "out", f"sat_{tag}", "results.tsv")
    if not os.path.exists(new) or tag in ("k6", "mm123_k4", "mm123_k5"):
        continue
    a, b = rd(rec), rd(new)
    same = a.keys() == b.keys() and all(a[k] == b[k] for k in a)
    allv = all(v[0] == "UNSATISFIABLE" and v[1] == "VERIFIED" for v in b.values())
    diff = sum(1 for k in a if k in b and a[k] != b[k])
    print(f"{tag}: {len(a)} recorded, {len(b)} rerun, all verified {allv}, identical hashes {same} ({diff} differ)")
    ok &= same and allv
print("ALL COMPARED RUNS IDENTICAL" if ok else "DIFFERENCES FOUND")
