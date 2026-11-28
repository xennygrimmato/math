#!/usr/bin/env python3
"""Kill test for 'verified quantised kernels': the two requantisation routines that ship in
TFLite/LiteRT (gemmlowp 'double rounding' vs 'single rounding'), modelled bit-precisely.
  double(x, M, s) = RoundingDivideByPOT(SaturatingRoundingDoublingHighMul(x, M), -s)   (s <= 0)
  single(x, M, s) = (x*M + 2^(30-s)) >> (31-s)                                         (64-bit)
Questions: (1) do they differ (SMT witness)?  (2) can they differ by 2 or more (SMT proof attempt)?
(3) how often do they differ on random inputs, and which one equals round-to-nearest of the exact
rational x*M/2^(31-s)?  Python integers are the independent reference for the SMT model.
"""
import random, sys, time
from fractions import Fraction
from z3 import *

def srdhm_py(a, b):
    if a == b == -2**31: return 2**31 - 1
    ab = a * b
    nudge = (1 << 30) if ab >= 0 else (1 - (1 << 30))
    q = abs(ab + nudge) >> 31            # C division truncates toward zero
    return q if ab + nudge >= 0 else -q
def rdbp_py(x, e):
    mask = (1 << e) - 1
    rem = x & mask
    thr = (mask >> 1) + (1 if x < 0 else 0)
    return (x >> e) + (1 if rem > thr else 0)
def double_py(x, M, s): return rdbp_py(srdhm_py(x, M), -s)
def single_py(x, M, s):
    ts = 31 - s
    return (x * M + (1 << (ts - 1))) >> ts
def nearest_py(x, M, s):   # round half away from zero of the exact rational
    q = Fraction(x * M, 1 << (31 - s))
    f = abs(q); r = int(f + Fraction(1, 2))
    return r if q >= 0 else -r

# the example reported in tensorflow issue 25087
x, M, s = 7984, 1583594044, -9
print("issue-25087 example: double =", double_py(x, M, s), " single =", single_py(x, M, s),
      " exact =", float(Fraction(x * M, 1 << 40)))

# (3) statistics
random.seed(1)
n = 400000; d_ne_s = d_wrong = s_wrong = 0; maxdiff = 0
for _ in range(n):
    x = random.randint(-2**20, 2**20); M = random.randint(2**30, 2**31 - 1); s = -random.randint(1, 12)
    d, g, e = double_py(x, M, s), single_py(x, M, s), nearest_py(x, M, s)
    d_ne_s += d != g; d_wrong += d != e; s_wrong += g != e; maxdiff = max(maxdiff, abs(d - g))
print(f"random (|x|<=2^20, shift 1..12, n={n}): double!=single {d_ne_s} ({100*d_ne_s/n:.3f}%), "
      f"double!=nearest {d_wrong}, single!=nearest(half away) {s_wrong}, max|double-single|={maxdiff}")

# SMT model
X, Mv, E = BitVec('x', 32), BitVec('M', 32), BitVec('e', 32)     # e = -s in [0,31]
x64, m64, e64 = SignExt(32, X), SignExt(32, Mv), ZeroExt(32, E)
ab = x64 * m64
nudge = If(ab >= 0, BitVecVal(1 << 30, 64), BitVecVal(1 - (1 << 30), 64))
t = ab + nudge
hm = If(t >= 0, t >> 31, -((-t) >> 31))          # truncating division by 2^31 (no saturation case: M>0)
mask = (BitVecVal(1, 64) << e64) - 1
rem = hm & mask
thr = LShR(mask, 1) + If(hm < 0, BitVecVal(1, 64), BitVecVal(0, 64))
dbl = (hm >> e64) + If(rem > thr, BitVecVal(1, 64), BitVecVal(0, 64))
sgl = (ab + (BitVecVal(1, 64) << (e64 + 30))) >> (e64 + 31)
dom = And(Mv >= (1 << 30), Mv <= (2**31 - 1), ULE(E, 31), E >= 0)

def ask(name, extra, timeout_s):
    S = Solver(); S.set("timeout", timeout_s * 1000); S.add(dom, extra)
    t0 = time.time(); r = S.check(); dt = time.time() - t0
    msg = f"{name}: {r} in {dt:.1f}s"
    if r == sat:
        m = S.model(); xv, mv, ev = m[X].as_signed_long(), m[Mv].as_signed_long(), m[E].as_long()
        msg += f"  witness x={xv} M={mv} shift={-ev}: double={double_py(xv, mv, -ev)} single={single_py(xv, mv, -ev)}"
        assert double_py(xv, mv, -ev) != single_py(xv, mv, -ev)
    print(msg, flush=True)

ask("Q1 exists double != single", dbl != sgl, 120)
ask("Q2 exists |double - single| >= 2 (all 2^32 x, all M, all shifts)", Or(dbl - sgl >= 2, sgl - dbl >= 2), int(sys.argv[1]) if len(sys.argv) > 1 else 300)
for bits in (8, 12, 16):
    lim = 1 << (bits - 1)
    ask(f"Q2 restricted to |x| < 2^{bits-1}", And(X < lim, X >= -lim, Or(dbl - sgl >= 2, sgl - dbl >= 2)), 120)
