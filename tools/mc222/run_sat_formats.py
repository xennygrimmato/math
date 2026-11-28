#!/usr/bin/env python3
"""Proof-producing SAT run for "no XOR-AND circuit with k AND gates" for the formats of
README_formats.md.  Same scheme as run_sat_mm123.py (left unchanged), parametrised by problem:
roots from plane_orbits_<problem>.txt (orbits_formats.py), k - rem helper positions per cube,
where rem = number of targets (all targets are independent modulo the affine functions), so there
are (#orbits) x C(k, k - rem) cubes.  The CNF is produced by `gen_cnf.py <base problem>`, where the
base problem is the name without a trailing "x" (the "x" groups only change the roots).
For each cube: generate CNF, solve with CaDiCaL writing an LRAT proof, check it with lrat-check,
record sha256/size of CNF and proof, delete both.  Resumable.  At the end it checks that every
cube is present, UNSAT and VERIFIED, and prints totals.

usage: run_sat_formats.py <cadical> <lrat-check> <problem> <k> [workers] [--roots i:j]
Results: out/sat_<problem>_k<k>/results.tsv
"""
import hashlib, itertools, os, subprocess, sys, time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
CAD, CHK, PROB, K = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
WORKERS = int(sys.argv[5]) if len(sys.argv) > 5 and not sys.argv[5].startswith("--") else 3
BASE = PROB[:-1] if PROB.endswith("x") else PROB
REM = {"mm223": 6, "mm124": 4, "mm133": 3, "sq22": 3, "comm22": 3, "sym22": 4}[BASE]
NH = K - REM
OUT = os.path.join(HERE, "out", f"sat_{PROB}_k{K}")
os.makedirs(OUT, exist_ok=True)
RES = os.path.join(OUT, "results.tsv")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def job(arg):
    r, a, b, H = arg
    hs = ",".join(map(str, H)) if H else "none"
    tag = f"r{r}_h" + ("".join(map(str, H)) if H else "none")
    cnf, prf, sol = (os.path.join(OUT, tag + e) for e in (".cnf", ".lrat", ".out"))
    with open(cnf, "w") as f:
        subprocess.run([sys.executable, os.path.join(HERE, "gen_cnf.py"), BASE, str(K),
                        "--root", f"{a},{b}", "--helpers", hs], stdout=f, check=True)
    t0 = time.time()
    with open(sol, "w") as f:
        subprocess.run([CAD, "-q", "--lrat=true", "--binary=false", cnf, prf], stdout=f)
    t1 = time.time()
    verdict = open(sol).readline().strip()
    chk = "-"
    if verdict == "s UNSATISFIABLE":
        out = subprocess.run([CHK, cnf, prf], capture_output=True, text=True).stdout
        chk = "VERIFIED" if "c VERIFIED" in out.splitlines() else "PROOF-FAILED"
    t2 = time.time()
    line = "\t".join(map(str, [r, a, b, hs, verdict.replace("s ", ""), chk, f"{t1-t0:.2f}", f"{t2-t1:.2f}",
                               os.path.getsize(cnf), sha(cnf), os.path.getsize(prf) if os.path.exists(prf) else 0,
                               sha(prf) if os.path.exists(prf) else "-"]))
    if verdict == "s SATISFIABLE":
        circ = os.path.join(OUT, tag + "_circuit.txt")
        with open(circ, "w") as f:
            subprocess.run([sys.executable, os.path.join(HERE, "gen_cnf.py"), BASE, str(K), "--root", f"{a},{b}",
                            "--helpers", hs, "--decode", sol], stdout=f, check=True)
        line += "\tSAT-CIRCUIT " + circ
        for p in (cnf, prf):
            if os.path.exists(p):
                os.remove(p)
    else:
        for p in (cnf, prf, sol):
            if os.path.exists(p):
                os.remove(p)
    return line


def all_cubes(roots, lo, hi):
    return [(r, a, b, H) for r, (a, b) in enumerate(roots) if lo <= r < hi
            for H in itertools.combinations(range(K), NH)]


def summarize(roots, lo, hi):
    need = {(r, a, b, ",".join(map(str, H)) if H else "none") for (r, a, b, H) in all_cubes(roots, lo, hi)}
    ok, bad, ts, tc, lrat, mx = set(), [], 0.0, 0.0, 0, 0
    for l in open(RES):
        w = l.rstrip("\n").split("\t")
        if w[0] == "root":
            continue
        key = (int(w[0]), int(w[1]), int(w[2]), w[3])
        if key not in need:
            continue
        if w[4] == "UNSATISFIABLE" and w[5] == "VERIFIED":
            ok.add(key)
            ts += float(w[6]); tc += float(w[7]); lrat += int(w[10]); mx = max(mx, int(w[10]))
        else:
            bad.append(l.strip())
    missing = need - ok
    print(f"{PROB} k={K} roots {lo}..{hi}: cubes needed {len(need)}, verified UNSAT {len(ok)}, missing {len(missing)}, other lines {len(bad)}")
    print(f"solver time {ts:.1f} s, LRAT check time {tc:.1f} s, total LRAT {lrat/1e6:.1f} MB, largest {mx/1e6:.1f} MB")
    for b in bad:
        print("NOT UNSAT/VERIFIED:", b)
    if missing or bad:
        return False
    print("ALL CUBES UNSAT WITH CHECKED LRAT PROOFS")
    return True


if __name__ == "__main__":
    roots = [tuple(map(int, l.split()[:2])) for l in open(os.path.join(HERE, f"plane_orbits_{PROB}.txt"))]
    lo, hi = 0, len(roots)
    if "--roots" in sys.argv:
        lo, hi = map(int, sys.argv[sys.argv.index("--roots") + 1].split(":"))
        hi = min(hi, len(roots))
    done = set()
    if os.path.exists(RES):
        for l in open(RES):
            w = l.split("\t")
            if w[0] != "root" and w[5] == "VERIFIED":
                done.add((int(w[0]), w[3]))
    else:
        with open(RES, "w") as f:
            f.write("root\ta\tb\thelpers\tverdict\tproof\tsolve_s\tcheck_s\tcnf_bytes\tcnf_sha256\tlrat_bytes\tlrat_sha256\n")
    jobs = [j for j in all_cubes(roots, lo, hi) if (j[0], ",".join(map(str, j[3])) if j[3] else "none") not in done]
    # hardest cubes (helper set {0,1,...}) first, so the long ones do not end up last
    jobs.sort(key=lambda j: (j[3], j[0]))
    print(f"{len(jobs)} cubes to run", flush=True)
    with Pool(WORKERS) as pool, open(RES, "a") as f:
        for line in pool.imap_unordered(job, jobs):
            f.write(line + "\n")
            f.flush()
            print(line[:120], flush=True)
            if line.split("\t")[4] == "SATISFIABLE":
                print("!!! SAT cube found:", line, flush=True)
    sys.exit(0 if summarize(roots, lo, hi) else 1)
