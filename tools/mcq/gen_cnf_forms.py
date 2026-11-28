#!/usr/bin/env python3
"""CNF for "there is an XOR-AND circuit with exactly k AND gates computing the given targets",
for targets given as ANF strings.

This is a thin wrapper: the encoding itself is `encode` of tools/mc222/gen_cnf.py (imported
unchanged; see tools/mc222/README.md section 4 for what it encodes and Lemma H for the
helper cubes).  Only the target definitions are supplied here.

Problem string:  "<n>:<poly>;<poly>;..."   e.g.  "5:x0x1+x2x3;x0x2+x1x4;x0x4"

With --quadratic, unit clauses forbid every AND gate from using an earlier AND gate, so the CNF
says "there is a QUADRATIC circuit with k AND gates" (MC_q <= k).

usage: gen_cnf_forms.py "<problem>" <k> [--root a,b] [--helpers i,j,..] [--quadratic] > file.cnf
       gen_cnf_forms.py "<problem>" <k> [--root a,b] [--helpers ..] --decode solver_output > circuit.txt
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("mc222_gen_cnf", os.path.join(HERE, "..", "mc222", "gen_cnf.py"))
G = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(G)


def parse_problem(problem):
    n, polys = problem.split(":")
    n = int(n)
    out = []
    for s in polys.split(";"):
        monos = []
        for term in s.strip().split("+"):
            term = term.strip()
            if term == "1":
                monos.append(())
            else:
                idx = tuple(int(t) for t in re.findall(r"x(\d+)", term))
                assert idx and "".join(f"x{i}" for i in idx) == term and max(idx) < n, f"bad term {term!r}"
                monos.append(idx)
        out.append(monos)
    return n, out


def targets(problem):
    n, polys = parse_problem(problem)

    def mk(monos):
        def f(x):
            v = 0
            for mono in monos:
                v ^= int(all(x[i] for i in mono))
            return v
        return f
    return n, [mk(m) for m in polys]


G.targets = targets  # the only change: where encode() gets its target functions from


def decode(problem, k, root, helper, model_path):
    """solver model -> circuit file in the format of verify_generic.py (with T lines)"""
    f, sel, outs, n = G.encode(problem, k, root, helper)
    true = set()
    for line in open(model_path):
        if line.startswith("v "):
            true.update(int(t) for t in line.split()[1:] if int(t) > 0)
    gen = lambda c: 1 + c if c < n else n + 1 + (c - n)
    s = f"# problem custom n={n} ands={k} (decoded SAT model)\n"
    for t, p in enumerate(problem.split(":")[1].split(";")):
        s += f"T t{t} {p.strip()}\n"
    for Ls, Rs in sel:
        s += "G " + " ".join(str(gen(c)) for c, v in enumerate(Ls) if v in true)
        s += " | " + " ".join(str(gen(c)) for c, v in enumerate(Rs) if v in true) + "\n"
    for t, (e0, ell, lam) in enumerate(outs):
        lst = ([0] if e0 in true else []) + [1 + j for j, v in enumerate(ell) if v in true] \
            + [n + 1 + i for i, v in enumerate(lam) if v in true]
        s += f"O t{t} " + " ".join(map(str, lst)) + "\n"
    return s


if __name__ == "__main__":
    problem, k = sys.argv[1], int(sys.argv[2])
    root = None
    if "--root" in sys.argv:
        a, b = sys.argv[sys.argv.index("--root") + 1].split(",")
        root = (int(a), int(b))
    helper = None
    if "--helpers" in sys.argv:
        hs = sys.argv[sys.argv.index("--helpers") + 1]
        helper = frozenset(int(t) for t in hs.split(",") if t not in ("", "none"))
    if "--decode" in sys.argv:
        sys.stdout.write(decode(problem, k, root, helper, sys.argv[sys.argv.index("--decode") + 1]))
        sys.exit(0)
    f, sel, outs, n = G.encode(problem, k, root, helper)
    quadratic = "--quadratic" in sys.argv
    if quadratic:
        # quadratic circuits only: no AND gate may take an earlier AND gate as input
        for Ls, Rs in sel:
            for c in range(n, len(Ls)):
                f.add([-Ls[c]])
                f.add([-Rs[c]])
    sys.stdout.write(f"c gen_cnf_forms problem={problem} k={k} root={root} helper={helper} quadratic={quadratic}\n")
    sys.stdout.write(f.dimacs())
