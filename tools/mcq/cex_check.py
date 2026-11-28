#!/usr/bin/env python3
"""Self-contained check of the counterexample (no imports, no other file of this repository).

Four quadratic forms in six Boolean variables x0..x5:

    t0 = x0x1 + x2x3
    t1 = x0x4 + x2x5
    t2 = x0x4 + x0x5 + x2x4
    t3 = x0x2 + x1x4 + x3x5

Claim 1.  A circuit over {AND, XOR, 1} with 6 AND gates computes them (CIRCUIT below; three of
          its AND gates take earlier AND gates as inputs and compute functions of degree 4).
Claim 2.  No QUADRATIC circuit with 6 AND gates computes them, where quadratic means that every
          AND gate multiplies two affine functions of the inputs.  Equivalently: t0..t3 do not
          lie, modulo affine functions, in the span of 6 products of two linear forms.
Claim 3.  A quadratic circuit with 7 AND gates computes them (QUADRATIC7 below).

Hence MC <= 6 < 7 = MC_q for this set.

How each claim is checked here
  1, 3: the circuits are evaluated on all 64 inputs.
  2:    Write a function of degree <= 2 modulo affine functions as its set of monomials x_i x_j
        (a 15-bit mask); a product of two affine functions gives the mask of the product of
        their linear parts.  R = set of masks of products l*l' of two distinct nonzero linear
        forms (651 masks, computed below by multiplying out).
        Suppose T = span(t0..t3) were contained in the span of 6 elements of R.  Enlarge that
        span to a 6-dimensional space W spanned by elements of R (possible: R spans everything).
        Two of the spanning elements, r1 and r2, are independent modulo T, so W = T + <r1, r2>.
        So it is enough to run over ALL pairs {r1, r2} from R with dim(T + <r1, r2>) = 6 and to
        verify that the elements of R lying in W = T + <r1, r2> span less than W.
        That is 211 575 pairs, 64 elements each.  Takes about a minute.
"""
from itertools import combinations, product

N = 6
PAIRS = [(i, j) for i in range(N) for j in range(i + 1, N)]
PIDX = {p: t for t, p in enumerate(PAIRS)}

TARGETS = {
    "t0": [(0, 1), (2, 3)],
    "t1": [(0, 4), (2, 5)],
    "t2": [(0, 4), (0, 5), (2, 4)],
    "t3": [(0, 2), (1, 4), (3, 5)],
}


def target_value(name, x):
    v = 0
    for i, j in TARGETS[name]:
        v ^= x[i] & x[j]
    return v


# A circuit is a list of AND gates; each gate is a pair of lists of "wires" to be XORed.
# Wires: "1", "x0".."x5", "g0", "g1", ... (earlier gates).  Outputs: lists of wires to be XORed.
CIRCUIT = {
    "gates": [
        (["x0"], ["x2", "x4"]),                                   # g0 = x0 (x2 + x4)
        (["x0", "x2"], ["x0", "x4", "x5"]),                       # g1 = (x0 + x2)(x0 + x4 + x5)
        (["x2"], ["x0", "x5"]),                                   # g2 = x2 (x0 + x5)
        # with p = x0x5 + x2x4 + x2x5 = x0 + g0 + g1  and  q = x0x4 + x2x5 = g0 + g2:
        (["x3", "x4", "g0", "g1"], ["x1", "g0", "g2"]),           # g3 = (x0 + x3 + x4 + p)(x1 + q)
        (["x0", "x3", "g0", "g1"], ["x1", "x2", "x5", "g0", "g2"]),  # g4 = (x3 + p)(x1 + x2 + x5 + q)
        (["x0", "x3", "x4", "g0", "g1"], ["x1", "x2", "g0", "g2"]),  # g5 = (x3 + x4 + p)(x1 + x2 + q)
    ],
    "outputs": None,  # found below by linear algebra and then checked on all inputs
}

# Seven products of linear forms whose span (modulo affine functions) contains t0..t3.
QUADRATIC7 = {
    "gates": None,    # filled in below from an explicit space W, then checked on all inputs
    "outputs": None,
}


def evaluate(gates, x):
    val = {"1": 1}
    for i in range(N):
        val[f"x{i}"] = x[i]
    for gi, (u, v) in enumerate(gates):
        for w in u + v:
            assert w in val, "gate uses a wire that is not yet defined"
        a = 0
        for w in u:
            a ^= val[w]
        b = 0
        for w in v:
            b ^= val[w]
        val[f"g{gi}"] = a & b
    return val


def solve_outputs(gates):
    """express each target as an XOR of wires (1, inputs, gates) by Gaussian elimination on
    truth tables; returns None if some target is not in the span"""
    wires = ["1"] + [f"x{i}" for i in range(N)] + [f"g{i}" for i in range(len(gates))]
    pts = list(product([0, 1], repeat=N))
    vals = [evaluate(gates, x) for x in pts]
    col = {w: sum(vals[p][w] << p for p in range(len(pts))) for w in wires}
    basis = []  # (vector, set of wires)
    for w in wires:
        vec, comb = col[w], {w}
        for bv, bc in basis:
            if vec ^ bv < vec:
                vec ^= bv
                comb = comb ^ bc
        if vec:
            basis.append((vec, comb))   # insertion order: later vectors lack the top bits of earlier ones
    outs = {}
    for name in TARGETS:
        vec = sum(target_value(name, pts[p]) << p for p in range(len(pts)))
        comb = set()
        for bv, bc in basis:
            if vec ^ bv < vec:
                vec ^= bv
                comb = comb ^ bc
        if vec:
            return None
        outs[name] = sorted(comb, key=wires.index)
    return outs


def check_circuit(circ, label, quadratic):
    gates, outs = circ["gates"], circ["outputs"]
    if quadratic:
        for u, v in gates:
            assert all(not w.startswith("g") for w in u + v), "not a quadratic circuit"
    for x in product([0, 1], repeat=N):
        val = evaluate(gates, x)
        for name in TARGETS:
            got = 0
            for w in outs[name]:
                got ^= val[w]
            assert got == target_value(name, x), f"{label}: wrong value of {name} at {x}"
    print(f"{label}: {len(gates)} AND gates, all 4 outputs correct on all 64 inputs")
    for gi, (u, v) in enumerate(gates):
        print(f"    g{gi} = ({' + '.join(u)}) * ({' + '.join(v)})")
    for name in TARGETS:
        print(f"    {name} = {' + '.join(outs[name])}")


# ---------------------------------------------------------------- forms as masks
def mask_of_product(l1, l2):
    """quadratic part of (sum_{i in l1} x_i)(sum_{j in l2} x_j) modulo x^2 = x"""
    m = 0
    for i in range(N):
        for j in range(N):
            if (l1 >> i) & 1 and (l2 >> j) & 1 and i != j:
                m ^= 1 << PIDX[(min(i, j), max(i, j))]
    return m


def span_dim(vectors):
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def main():
    # Claim 1
    CIRCUIT["outputs"] = solve_outputs(CIRCUIT["gates"])
    assert CIRCUIT["outputs"] is not None, "targets are not in the span of the gates"
    check_circuit(CIRCUIT, "Claim 1, general circuit", quadratic=False)

    T = [sum(1 << PIDX[p] for p in TARGETS[name]) for name in TARGETS]
    assert span_dim(T) == 4
    R = {}
    for l1 in range(1, 1 << N):
        for l2 in range(l1 + 1, 1 << N):
            R.setdefault(mask_of_product(l1, l2), (l1, l2))
    assert 0 not in R and len(R) == 651
    rlist = sorted(R)
    telems = [0]
    for t in T:
        telems += [e ^ t for e in telems]

    # Claim 3: a 7-dimensional space W containing T and spanned by elements of R
    lin = lambda l: [f"x{i}" for i in range(N) if (l >> i) & 1]
    helpers = [mask_of_product(1, 2), mask_of_product(1, 4), mask_of_product(1 << 4, (1 << 1) | (1 << 5))]
    welems = list(telems)
    for h in helpers:
        welems += [e ^ h for e in welems]
    chosen = []
    for e in welems:
        if e in R and span_dim(chosen + [e]) > len(chosen):
            chosen.append(e)
    assert len(chosen) == 7 and span_dim(chosen + T) == 7
    QUADRATIC7["gates"] = [(lin(R[e][0]), lin(R[e][1])) for e in chosen]
    QUADRATIC7["outputs"] = solve_outputs(QUADRATIC7["gates"])
    assert QUADRATIC7["outputs"] is not None
    check_circuit(QUADRATIC7, "Claim 3, quadratic circuit", quadratic=True)

    # Claim 2
    assert span_dim([e for e in telems if e in R]) < 4            # T itself (covers smaller W)
    pairs = 0
    for r1, r2 in combinations(rlist, 2):
        if span_dim(T + [r1, r2]) < 6:
            # then W = T + <r1, r2> has dimension <= 5; such W are covered when they are
            # enlarged to dimension 6 by another element of R, so nothing to do here
            continue
        pairs += 1
        w = [e ^ a for e in telems for a in (0, r1, r2, r1 ^ r2)]
        d = span_dim([e for e in w if e in R])
        assert d < 6, f"T lies in a 6-dimensional space spanned by products: {r1:x} {r2:x}"
    print(f"Claim 2: none of the {pairs} six-dimensional spaces T + <r1, r2> (r1, r2 products of linear forms)")
    print("         is spanned by products of linear forms; so no quadratic circuit with 6 AND gates exists")
    print("COUNTEREXAMPLE VERIFIED: MC <= 6 < 7 = MC_q")


if __name__ == "__main__":
    main()
