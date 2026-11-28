#!/usr/bin/env python3
"""SAT search for XOR-AND circuits with exactly k AND gates (multiplicative complexity).

Model (same as tools/mc222, re-implemented independently and kept minimal):
  gate i:  g_i = L_i * R_i, with L_i, R_i F2-linear combinations (no constant; WLOG, since
           (L+1)R = LR + R and R already lies in the span) of inputs and earlier gates;
  output:  f_t = e_t + sum ell_{t,j} x_j + sum lam_{t,i} g_i.
Truth-table encoding over all 2^n inputs.  Every SAT answer is decoded and re-checked by
direct evaluation against the specification (function `verify`).  UNSAT answers here are
solver verdicts WITHOUT a checked proof (scouting only).

usage: mcsat.py <problem> <k> [solver]     prints: problem k SAT|UNSAT seconds [circuit]
"""
import sys, time
from pysat.solvers import Solver


def bits(v, n):
    return [(v >> i) & 1 for i in range(n)]


def val(bs):
    return sum(b << i for i, b in enumerate(bs))


def spec(problem):
    """returns n, m, f where f(x: tuple of n bits) -> tuple of m bits"""
    name, arg = problem.rstrip("0123456789"), int(problem[len(problem.rstrip("0123456789")):])
    w = arg
    if name == "popcount":      # Hamming weight of w bits
        m = w.bit_length()
        return w, m, lambda x: tuple(bits(sum(x), m))
    if name == "lt":            # a < b, unsigned w-bit
        return 2*w, 1, lambda x: (int(val(x[:w]) < val(x[w:])),)
    if name == "max":           # max(a, b), unsigned w-bit
        return 2*w, w, lambda x: tuple(bits(max(val(x[:w]), val(x[w:])), w))
    if name == "minmax":        # compare-exchange: (min, max); min = a^b^max is free, same MC as max
        return 2*w, 2*w, lambda x: tuple(bits(min(val(x[:w]), val(x[w:])), w) + bits(max(val(x[:w]), val(x[w:])), w))
    if name == "relu":          # ReLU of a two's-complement w-bit value (single input)
        def f(x):
            v = val(x) - (1 << w if x[w-1] else 0)
            return tuple(bits(max(v, 0), w - 1))
        return w, w - 1, f
    if name == "relushare":     # ReLU((a + b) mod 2^w) for additive shares a, b (two's complement)
        def f(x):
            s = (val(x[:w]) + val(x[w:])) % (1 << w)
            v = s - (1 << w if s >> (w-1) else 0)
            return tuple(bits(max(v, 0), w - 1))
        return 2*w, w - 1, f
    if name == "signshare":     # msb of (a + b) mod 2^w  (the "DReLU" bit)
        return 2*w, 1, lambda x: ((((val(x[:w]) + val(x[w:])) >> (w-1)) & 1),)
    if name == "add":           # a + b with carry out
        return 2*w, w + 1, lambda x: tuple(bits(val(x[:w]) + val(x[w:]), w + 1))
    if name == "mul":           # full w x w unsigned product
        return 2*w, 2*w, lambda x: tuple(bits(val(x[:w]) * val(x[w:]), 2*w))
    if name == "mullo":         # low half
        return 2*w, w, lambda x: tuple(bits((val(x[:w]) * val(x[w:])) % (1 << w), w))
    if name == "argmaxthree":   # index (2 bits) of the first maximum among three w-bit values
        def f(x):
            vs = [val(x[i*w:(i+1)*w]) for i in range(3)]
            return tuple(bits(vs.index(max(vs)), 2))
        return 3*w, 2, f
    if name == "satadd":        # signed saturating addition of two w-bit two's-complement values
        def f(x):
            sg = lambda v: v - (1 << w if v >> (w-1) else 0)
            s = sg(val(x[:w])) + sg(val(x[w:]))
            s = max(-(1 << (w-1)), min((1 << (w-1)) - 1, s))
            return tuple(bits(s % (1 << w), w))
        return 2*w, w, f
    raise SystemExit("unknown problem " + problem)


class Enc:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def AND(self, a, b):
        c = self.new()
        self.cl += [[-c, a], [-c, b], [c, -a, -b]]
        return c

    def XOR(self, a, b):
        c = self.new()
        self.cl += [[-c, a, b], [-c, -a, -b], [c, -a, b], [c, a, -b]]
        return c

    def xor_list(self, lits):
        """returns a literal equal to the XOR of lits, or None for the empty XOR (= 0)"""
        if not lits:
            return None
        acc = lits[0]
        for l in lits[1:]:
            acc = self.XOR(acc, l)
        return acc


def build(n, m, f, k):
    E = Enc()
    P = 1 << n
    X = [bits(p, n) for p in range(P)]
    F = [f(tuple(x)) for x in X]
    a = [[[E.new() for _ in range(n)] for _ in range(2)] for _ in range(k)]       # a[i][side][j]
    b = [[[E.new() for _ in range(i)] for _ in range(2)] for i in range(k)]       # b[i][side][h]
    e = [E.new() for _ in range(m)]
    ell = [[E.new() for _ in range(n)] for _ in range(m)]
    lam = [[E.new() for _ in range(k)] for _ in range(m)]
    g = [[None] * P for _ in range(k)]
    for i in range(k):
        for s in range(2):   # each side is a non-zero form
            E.cl.append(a[i][s] + b[i][s])
        for p in range(P):
            side = []
            for s in range(2):
                lits = [a[i][s][j] for j in range(n) if X[p][j]]
                lits += [E.AND(b[i][s][h], g[h][p]) for h in range(i)]
                side.append(E.xor_list(lits))
            if side[0] is None or side[1] is None:
                gv = E.new(); E.cl.append([-gv])
            else:
                gv = E.AND(side[0], side[1])
            g[i][p] = gv
    for t in range(m):
        for p in range(P):
            lits = [e[t]] + [ell[t][j] for j in range(n) if X[p][j]]
            lits += [E.AND(lam[t][i], g[i][p]) for i in range(k)]
            o = E.xor_list(lits)
            E.cl.append([o] if F[p][t] else [-o])
    # light symmetry breaking: every gate is used by a later gate or an output
    for i in range(k):
        E.cl.append([lam[t][i] for t in range(m)] + [b[h][s][i] for h in range(i+1, k) for s in range(2)])
    return E, (a, b, e, ell, lam)


def decode(model, vars_, n, m, k):
    a, b, e, ell, lam = vars_
    T = lambda v: model[v-1] > 0
    gates = [tuple(([j for j in range(n) if T(a[i][s][j])], [h for h in range(i) if T(b[i][s][h])]) for s in range(2))
             for i in range(k)]
    outs = [(int(T(e[t])), [j for j in range(n) if T(ell[t][j])], [i for i in range(k) if T(lam[t][i])]) for t in range(m)]
    return gates, outs


def verify(n, m, f, gates, outs):
    for p in range(1 << n):
        x = bits(p, n)
        g = []
        for (L, R) in gates:
            ev = lambda S: (sum(x[j] for j in S[0]) + sum(g[h] for h in S[1])) & 1
            g.append(ev(L) & ev(R))
        y = tuple((c + sum(x[j] for j in xs) + sum(g[i] for i in gs)) & 1 for (c, xs, gs) in outs)
        if y != tuple(f(tuple(x))):
            return False
    return True


def show(gates, outs):
    fm = lambda S: "+".join([f"x{j}" for j in S[0]] + [f"g{h}" for h in S[1]]) or "0"
    s = [f"g{i}=({fm(L)})*({fm(R)})" for i, (L, R) in enumerate(gates)]
    s += [f"y{t}=" + "+".join(([str(c)] if c else []) + [f"x{j}" for j in xs] + [f"g{i}" for i in gs]) for t, (c, xs, gs) in enumerate(outs)]
    return "; ".join(s)


def and_depth(gates):
    d = []
    for (L, R) in gates:
        d.append(1 + max([d[h] for h in L[1] + R[1]] + [0]))
    return max(d) if d else 0


if __name__ == "__main__":
    problem, k = sys.argv[1], int(sys.argv[2])
    solver = sys.argv[3] if len(sys.argv) > 3 else "cadical195"
    n, m, f = spec(problem)
    t0 = time.time()
    E, vars_ = build(n, m, f, k)
    with Solver(name=solver, bootstrap_with=E.cl) as S:
        sat = S.solve()
        dt = time.time() - t0
        if sat:
            gates, outs = decode(S.get_model(), vars_, n, m, k)
            ok = verify(n, m, f, gates, outs)
            print(f"{problem} k={k} SAT {dt:.1f}s vars={E.nv} verified={ok} and_depth={and_depth(gates)} :: {show(gates, outs)}", flush=True)
            assert ok
        else:
            print(f"{problem} k={k} UNSAT {dt:.1f}s vars={E.nv} (solver verdict, no proof checked)", flush=True)
