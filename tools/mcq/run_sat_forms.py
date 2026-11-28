#!/usr/bin/env python3
"""Proof-producing SAT runs: for every row of a scan TSV with MCq > m, show that NO XOR-AND
circuit with MCq - 1 AND gates computes the space (so MC >= MCq for that space).

For a row (n, m, space, MCq) put k = MCq - 1.  By Lemma H of tools/mc222/README.md (valid for
any target set) a circuit with <= k gates exists iff for some set H of k - m gate positions
there is one with exactly k gates in normal form in which every gate outside H lies in
A + T + span(gates in H before it).  One CNF per H ("cube"); no first gate is fixed, no
symmetry and no induction hypothesis is used.  Each CNF (gen_cnf_forms.py, i.e. the encoder of
tools/mc222/gen_cnf.py) is solved by CaDiCaL writing an LRAT proof, which lrat-check verifies.
CNF and proof are hashed and deleted.  If k < m the row is skipped (dimension bound).
A SAT answer would be a counterexample to MC = MC_q: the model is decoded and kept.

usage: run_sat_forms.py <cadical> <lrat-check> <out.tsv> [--workers w] [--min-defect d] scan.tsv ...
"""
import hashlib
import itertools
import os
import subprocess
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))


def forms_to_problem(n, space_hex):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    polys = []
    for h in space_hex.split(","):
        f = int(h, 16)
        polys.append("+".join(f"x{i}x{j}" for t, (i, j) in enumerate(pairs) if (f >> t) & 1))
    return f"{n}:" + ";".join(polys)


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def job(arg):
    cad, chk, tmp, n, m, space, q, H = arg
    k = q - 1
    problem = forms_to_problem(n, space)
    hs = ",".join(map(str, H)) if H else "none"
    tag = f"n{n}_{space.replace(',', '_')}_k{k}_h" + "".join(map(str, H))
    cnf, prf, sol = (os.path.join(tmp, tag + e) for e in (".cnf", ".lrat", ".out"))
    with open(cnf, "w") as f:
        subprocess.run([sys.executable, os.path.join(HERE, "gen_cnf_forms.py"), problem, str(k), "--helpers", hs], stdout=f, check=True)
    t0 = time.time()
    with open(sol, "w") as f:
        subprocess.run([cad, "-q", "--lrat=true", "--binary=false", cnf, prf], stdout=f)
    t1 = time.time()
    verdict = open(sol).readline().strip()
    chkres = "-"
    if verdict == "s UNSATISFIABLE":
        out = subprocess.run([chk, cnf, prf], capture_output=True, text=True).stdout
        chkres = "VERIFIED" if "c VERIFIED" in out.splitlines() else "PROOF-FAILED"
    t2 = time.time()
    line = "\t".join(map(str, [n, m, space, q, k, hs, verdict.replace("s ", ""), chkres, f"{t1-t0:.2f}", f"{t2-t1:.2f}",
                               os.path.getsize(cnf), sha(cnf), os.path.getsize(prf) if os.path.exists(prf) else 0,
                               sha(prf) if os.path.exists(prf) else "-"]))
    if verdict == "s SATISFIABLE":
        circ = os.path.join(tmp, tag + "_circuit.txt")
        with open(circ, "w") as f:
            subprocess.run([sys.executable, os.path.join(HERE, "gen_cnf_forms.py"), problem, str(k), "--helpers", hs, "--decode", sol], stdout=f, check=True)
        line += "\tSAT-CIRCUIT " + circ
    else:
        for p in (cnf, prf, sol):
            if os.path.exists(p):
                os.remove(p)
    return line


if __name__ == "__main__":
    args = sys.argv[1:]
    workers, mindef = 3, 1
    for key in ("--workers", "--min-defect"):
        if key in args:
            i = args.index(key)
            v = int(args[i + 1])
            del args[i:i + 2]
            if key == "--workers":
                workers = v
            else:
                mindef = v
    cad, chk, res = args[0], args[1], args[2]
    tmp = os.path.join(HERE, "out", "sat_tmp")
    os.makedirs(tmp, exist_ok=True)
    rows = []
    for path in args[3:]:
        for l in open(path):
            if l[0].isdigit():
                w = l.split("\t")
                rows.append((int(w[0]), int(w[1]), w[3], int(w[5])))
    need = []
    for n, m, space, q in rows:
        k = q - 1
        if q - m < mindef or k < m:
            continue
        for H in itertools.combinations(range(k), k - m):
            need.append((n, m, space, q, H))
    done = set()
    if os.path.exists(res):
        for l in open(res):
            w = l.rstrip("\n").split("\t")
            if w[0] != "n" and w[6] == "UNSATISFIABLE" and w[7] == "VERIFIED":
                done.add((int(w[0]), w[2], int(w[4]), w[5]))
    else:
        with open(res, "w") as f:
            f.write("n\tm\tspace\tMCq\tk\thelpers\tverdict\tproof\tsolve_s\tcheck_s\tcnf_bytes\tcnf_sha256\tlrat_bytes\tlrat_sha256\n")
    key = lambda j: (j[0], j[2], j[3] - 1, ",".join(map(str, j[4])) if j[4] else "none")
    jobs = [(cad, chk, tmp) + j for j in need if key(j) not in done]
    print(f"{len(need)} cubes needed, {len(jobs)} to run", flush=True)
    sat = 0
    with Pool(workers) as pool, open(res, "a") as f:
        for line in pool.imap_unordered(job, jobs):
            f.write(line + "\n")
            f.flush()
            if line.split("\t")[6] != "UNSATISFIABLE" or line.split("\t")[7] != "VERIFIED":
                sat += 1
                print("!!! NOT (UNSAT and VERIFIED):", line, flush=True)
    # final completeness check from the file
    ok = set()
    ts = tc = 0.0
    lrat = 0
    for l in open(res):
        w = l.rstrip("\n").split("\t")
        if w[0] != "n" and w[6] == "UNSATISFIABLE" and w[7] == "VERIFIED":
            ok.add((int(w[0]), w[2], int(w[4]), w[5]))
            ts += float(w[8]); tc += float(w[9]); lrat += int(w[12])
    missing = [j for j in need if key(j) not in ok]
    print(f"cubes needed {len(need)}, UNSAT with verified LRAT proof {len(need) - len(missing)}, missing {len(missing)}")
    print(f"(whole file: solver {ts:.0f} s, proof check {tc:.0f} s, LRAT {lrat/1e6:.0f} MB)")
    print("ALL CUBES UNSAT WITH CHECKED LRAT PROOFS" if not missing else "INCOMPLETE")
    sys.exit(0 if not missing else 1)
