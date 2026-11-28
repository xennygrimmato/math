#!/usr/bin/env python3
"""Third, symbolic check of a circuit file: every gate and output is expanded as a polynomial
over F2 modulo x_i^2 = x_i (a set of monomials; no truth tables), printed, and each output is
compared with its target polynomial.  Shares no code with verify_generic.py's evaluation loop
or with the Rust programs.

usage: anf_check.py file
"""
import re
import sys


def mul(p, q):
    r = set()
    for a in p:
        for b in q:
            r ^= {a | b}          # monomials are frozensets of variable indices; x^2 = x
    return r


def show(p):
    if not p:
        return "0"
    key = lambda m: (len(m), sorted(m))
    return " + ".join("".join(f"x{i}" for i in sorted(m)) if m else "1" for m in sorted(p, key=key))


def main(path):
    n = int(re.search(r"n=(\d+)", open(path).readline()).group(1))
    gens = [{frozenset()}] + [{frozenset([i])} for i in range(n)]
    targets, outs = {}, {}
    ok = True
    gi = 0
    for raw in open(path):
        l = raw.split("#")[0].strip()
        if l.startswith("T "):
            w = l.split(None, 2)
            targets[w[1]] = {frozenset(int(t) for t in re.findall(r"x(\d+)", term)) for term in w[2].split("+")}
        elif l.startswith("G "):
            u, v = l[2:].split("|")
            lu, lv = set(), set()
            for t in u.split():
                lu ^= gens[int(t)]
            for t in v.split():
                lv ^= gens[int(t)]
            g = mul(lu, lv)
            gens.append(g)
            deg = max((len(m) for m in g), default=0)
            print(f"gate g{gi} = ({show(lu)}) * ({show(lv)})")
            print(f"        = {show(g)}        [degree {deg}]")
            gi += 1
        elif l.startswith("O "):
            w = l.split()
            outs[w[1]] = [int(t) for t in w[2:]]
    for name, lst in outs.items():
        p = set()
        for t in lst:
            p ^= gens[t]
        good = p == targets[name]
        ok &= good
        print(f"output {name} = {show(p)}   target {show(targets[name])}   {'EQUAL' if good else 'DIFFERENT'}")
    print("ALL OUTPUTS EQUAL THEIR TARGETS AS POLYNOMIALS" if ok else "MISMATCH")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1]) else 1)
