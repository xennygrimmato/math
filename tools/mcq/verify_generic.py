#!/usr/bin/env python3
"""Independent check of a circuit file (shares no code with the Rust search).

File format (as in tools/mc222, plus T lines that define the targets):
    T <name> <polynomial>      e.g.  T t0 x0x1+x2x3     (ANF; x_i^2 = x_i; "1" = constant)
    G <u-list> | <v-list>      one AND gate: (XOR of the listed generators) AND (XOR of ...)
    O <name> <list>            output <name> = XOR of the listed generators
Generator indices: 0 = constant 1, 1..n = inputs x0..x(n-1), n+1+i = AND gate i.

The circuit is evaluated on all 2^n inputs and every output is compared with its target
polynomial.  With --quadratic the script also checks that every AND gate takes only
generators 0..n as inputs (a "quadratic circuit": products of affine functions of the inputs).

usage: verify_generic.py [--quadratic] file...
"""
import re
import sys
from itertools import product


def parse_poly(s):
    monos = []
    for term in s.split("+"):
        term = term.strip()
        if term == "1":
            monos.append(())
        elif term == "0":
            continue
        else:
            idx = tuple(int(t) for t in re.findall(r"x(\d+)", term))
            assert idx and "".join(f"x{i}" for i in idx) == term, f"bad term {term!r}"
            monos.append(idx)
    return monos


def main(path, quadratic):
    head = open(path).readline()
    n = int(re.search(r"n=(\d+)", head).group(1))
    targets, gates, outs = {}, [], {}
    for raw in open(path):
        l = raw.split("#")[0].strip()
        if not l:
            continue
        if l.startswith("T "):
            w = l.split(None, 2)
            targets[w[1]] = parse_poly(w[2])
        elif l.startswith("G "):
            u, v = l[2:].split("|")
            gates.append(([int(t) for t in u.split()], [int(t) for t in v.split()]))
        elif l.startswith("O "):
            w = l.split()
            outs[w[1]] = [int(t) for t in w[2:]]
        else:
            raise SystemExit(f"bad line {l!r}")
    assert targets and set(targets) == set(outs), "targets and outputs differ"
    for i, (u, v) in enumerate(gates):
        assert all(0 <= t < n + 1 + i for t in u + v), "gate uses a later gate"
        if quadratic:
            assert all(t <= n for t in u + v), f"gate {i} is not a product of affine functions of the inputs"
    for x in product([0, 1], repeat=n):
        val = [1] + list(x)
        for u, v in gates:
            lu = 0
            for t in u:
                lu ^= val[t]
            lv = 0
            for t in v:
                lv ^= val[t]
            val.append(lu & lv)
        for name, monos in targets.items():
            want = 0
            for mono in monos:
                want ^= int(all(x[i] for i in mono))
            got = 0
            for t in outs[name]:
                got ^= val[t]
            assert got == want, f"mismatch at input {x}, output {name}"
    kind = "quadratic circuit" if quadratic else "circuit"
    print(f"OK: {path}: {kind}, n={n}, {len(gates)} AND gates, all {2**n} inputs, {len(outs)} outputs correct")


if __name__ == "__main__":
    args = sys.argv[1:]
    quad = "--quadratic" in args
    for p in args:
        if p != "--quadratic":
            main(p, quad)
