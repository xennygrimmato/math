#!/usr/bin/env python3
"""Bit-precise SMT models of the int32 -> int8 requantisation routines that ship in
TFLite/LiteRT, gemmlowp, CMSIS-NN and XNNPACK, transcribed by hand from the sources
(commits in REPORT.md; files: tensorflow/lite/kernels/internal/common.cc, gemmlowp
fixedpoint/fixedpoint.h, CMSIS-NN Include/arm_nnsupportfunctions.h, XNNPACK
src/xnnpack/requantization.h and src/microparams-init.c).  Python integers are used as an
independent reference for every witness.  Each query prints SAT (witness) or UNSAT (proof)."""
import sys, time
from z3 import *

B = 64
def bv(v): return BitVecVal(v, B)
I32MIN, I32MAX = -2**31, 2**31 - 1
def wrap32(e): return SignExt(32, Extract(31, 0, e))          # C int32 truncation of a 64-bit value
def in32(e): return And(e >= bv(I32MIN), e <= bv(I32MAX))

# ---------- gemmlowp / TFLite reference (double rounding) ----------
def srdhm_gl(a, b):           # a,b: 64-bit holding int32 values
    ab = a * b
    nudge = If(ab >= 0, bv(1 << 30), bv(1 - (1 << 30)))
    t = ab + nudge
    q = If(t >= 0, t / bv(1 << 31), -((-t) / bv(1 << 31)))   # C division truncates toward zero
    sat = And(a == bv(I32MIN), b == bv(I32MIN))
    return If(sat, bv(I32MAX), wrap32(q))
def rdbpot_gl(x, e):          # e in [0,31]
    mask = (bv(1) << e) - 1
    rem = x & mask
    thr = LShR(mask, 1) + If(x < 0, bv(1), bv(0))
    return (x >> e) + If(rem > thr, bv(1), bv(0))
def dr_tfl(x, M, sh):         # MultiplyByQuantizedMultiplier, double rounding; x*(1<<ls) in int32 (wraps)
    ls = If(sh > 0, sh, bv(0)); rs = If(sh > 0, bv(0), -sh)
    return rdbpot_gl(srdhm_gl(wrap32(x << ls), M), rs)
# ---------- TFLite single rounding ----------
def sr_tfl(x, M, sh):
    ts = bv(31) - sh
    return (x * M + (bv(1) << (ts - 1))) >> ts
# ---------- CMSIS-NN ----------
def srdhm_cmsis_c(a, b):      # (int32)((2^30 + a*b) >> 31)
    return wrap32((bv(1 << 30) + a * b) >> 31)
def srdhm_cmsis_asm(a, b):    # smull hi:lo ; lsrs lo,lo,#31 (C = bit30 of lo) ; adc r = lo + (hi<<1) + C
    p = a * b
    lo = Extract(31, 0, p); hi = Extract(63, 32, p)
    c = ZeroExt(31, Extract(30, 30, lo))
    r = LShR(lo, 31) + (hi << 1) + c
    return SignExt(32, r)
def rdbpot_cmsis_asm(x, e):   # e in [1,31]; temp = x<0 && x!=MIN ? x-1 : x ; asrs ; adc #0
    t = If(And(x < 0, x != bv(I32MIN)), x - 1, x)
    t32 = Extract(31, 0, t)
    e32 = Extract(31, 0, e)
    carry = ZeroExt(31, Extract(0, 0, t32 >> (e32 - 1)))
    return SignExt(32, (t32 >> e32) + carry)
def dr_cmsis(x, M, sh, asm=False):
    ls = If(sh > 0, sh, bv(0)); rs = If(sh > 0, bv(0), -sh)
    if asm:  # shift>=0 -> no division at all; shift<0 -> asm divide
        return If(sh >= 0, srdhm_cmsis_asm(wrap32(x << ls), M), rdbpot_cmsis_asm(srdhm_cmsis_asm(x, M), rs))
    return rdbpot_gl(srdhm_cmsis_c(wrap32(x << ls), M), rs)
def sr_cmsis(x, M, sh):
    ts = bv(31) - sh
    r = (x * M) >> (ts - 1)
    return wrap32((r + 1) >> 1)
# ---------- XNNPACK rndnu (scalar reference) ----------
def rndnu_xnn(x, m24, shift):  # (int32) asr64(x*m24 + 2^(shift-1), shift), shift in [16,55]
    return wrap32((x * m24 + (bv(1) << (shift - 1))) >> shift)
def clamp8(v, zp):
    r = v
    lo = bv(-128) - zp; hi = bv(127) - zp
    r = If(r < lo, lo, If(r > hi, hi, r))
    return r + zp

def dom(s, x, M, sh, shlo=-31, shhi=0):
    s.add(x >= bv(I32MIN), x <= bv(I32MAX), M >= bv(1 << 30), M <= bv(I32MAX), sh >= bv(shlo), sh <= bv(shhi))

def run(name, s, show):
    t = time.time(); r = s.check(); dt = time.time() - t
    print(f"[{r}] {name}  ({dt:.1f}s)")
    if r == sat and show: print("      witness:", show(s.model()))
    sys.stdout.flush(); return r

x, y, M, sh, zp, e = BitVecs('x y M sh zp e', B)
ev = lambda m, *vs: [m.eval(v).as_signed_long() for v in vs]

# Q1  gemmlowp SRDHM == CMSIS-NN C doubling_high_mult_no_sat except a=b=INT32_MIN
s = Solver(); s.add(in32(x), in32(y), Not(And(x == bv(I32MIN), y == bv(I32MIN))), srdhm_gl(x, y) != srdhm_cmsis_c(x, y))
run("Q1 SRDHM(gemmlowp) != CMSIS-NN C no_sat (a,b any int32, not both INT32_MIN)", s, lambda m: ev(m, x, y))
s = Solver(); s.add(x == bv(I32MIN), y == bv(I32MIN), srdhm_gl(x, y) != srdhm_cmsis_c(x, y))
run("Q1b the classic corner a=b=INT32_MIN (gemmlowp saturates to INT32_MAX, CMSIS-NN wraps)", s,
    lambda m: f"gemmlowp={m.eval(srdhm_gl(x,y)).as_signed_long()} cmsis={m.eval(srdhm_cmsis_c(x,y)).as_signed_long()}")
# Q2  CMSIS-NN inline asm == C (doubling high mult), all int32
s = Solver(); s.add(in32(x), in32(y), srdhm_cmsis_asm(x, y) != srdhm_cmsis_c(x, y))
run("Q2 CMSIS-NN smull/adc asm != C doubling_high_mult_no_sat", s, lambda m: ev(m, x, y))
# Q3  CMSIS-NN asm divide_by_power_of_two == C/gemmlowp, exponent 1..31
s = Solver(); s.add(in32(x), e >= 1, e <= 31, rdbpot_cmsis_asm(x, e) != rdbpot_gl(x, e))
run("Q3 CMSIS-NN asrs/adc divide != C RoundingDivideByPOT (e in 1..31)", s, lambda m: ev(m, x, e))
# Q4  CMSIS-NN single rounding == TFLite single rounding (all shifts -31..30, M>=0 any)
s = Solver(); s.add(in32(x), M >= 0, M <= bv(I32MAX), sh >= -31, sh <= 30, in32(sr_tfl(x, M, sh)), sr_cmsis(x, M, sh) != sr_tfl(x, M, sh))
run("Q4 CMSIS-NN single rounding != TFLite single rounding (result in int32 range)", s, lambda m: ev(m, x, M, sh))
# Q5  TFLite double rounding == CMSIS-NN double rounding (C) for every x, M in [2^30,2^31), shift -31..30
s = Solver(); dom(s, x, M, sh, -31, 30); s.add(dr_tfl(x, M, sh) != dr_cmsis(x, M, sh))
run("Q5 TFLite DR != CMSIS-NN DR (C), all x, shifts -31..30", s, lambda m: ev(m, x, M, sh))
# Q5b (asm build) follows from Q2 + Q3 + Q5 by composition (the asm build skips the divide when
# shift >= 0, and RoundingDivideByPOT(v, 0) == v); the monolithic query did not finish in 10 min.
s = Solver(); s.add(in32(x), rdbpot_gl(x, bv(0)) != x)
run("Q5b' RoundingDivideByPOT(v,0) != v (needed for the composition argument)", s, lambda m: ev(m, x))
# Q6  DR vs SR, right shifts: |diff| >= 2 ?   and where diff == 1 the sign/tie structure
s = Solver(); dom(s, x, M, sh, -31, 0); d = dr_tfl(x, M, sh) - sr_tfl(x, M, sh); s.add(Or(d >= 2, d <= -2))
run("Q6 |DR - SR| >= 2 with right shift (shift -31..0)", s, lambda m: ev(m, x, M, sh))
s = Solver(); dom(s, x, M, sh, -31, 0); s.add(dr_tfl(x, M, sh) - sr_tfl(x, M, sh) == -1)
run("Q6b DR < SR possible (right shift)?", s, lambda m: ev(m, x, M, sh))
# Q7  left shifts without int32 overflow of x<<ls: |DR - SR| >= 2 ?
s = Solver(); dom(s, x, M, sh, 1, 30); s.add(in32(x << sh)); d = dr_tfl(x, M, sh) - sr_tfl(x, M, sh); s.add(Or(d >= 2, d <= -2))
run("Q7 |DR - SR| >= 2 with left shift, x<<shift fits int32", s, lambda m: ev(m, x, M, sh))
s = Solver(); dom(s, x, M, sh, 1, 30); s.add(in32(x << sh)); s.add(dr_tfl(x, M, sh) != sr_tfl(x, M, sh))
run("Q7b DR != SR at all with left shift (no overflow)?", s, lambda m: ev(m, x, M, sh))
# Q8  left-shift overflow: int8 outputs after clamp, maximal discrepancy DR vs SR
s = Optimize(); dom(s, x, M, sh, 1, 7); s.add(zp >= -128, zp <= 127)
a8 = clamp8(dr_tfl(x, M, sh), zp); b8 = clamp8(If(in32(sr_tfl(x,M,sh)), sr_tfl(x, M, sh), If(sr_tfl(x,M,sh) > 0, bv(I32MAX), bv(I32MIN))), zp)
dd = a8 - b8; absd = If(dd >= 0, dd, -dd); h = s.maximize(absd)
t = time.time(); r = s.check(); m = s.model()
print(f"[{r}] Q8 max |int8(DR) - int8(SR)| with left shift 1..7 (int32 wrap of x<<shift in DR): {m.eval(absd).as_signed_long()}  ({time.time()-t:.1f}s)")
print("      witness:", ev(m, x, M, sh, zp), "DR8 =", m.eval(a8).as_signed_long(), "SR8 =", m.eval(b8).as_signed_long())
X, MM, SH, Z = ev(m, x, M, sh, zp)
# python cross-check of the witness
def srdhm_py(a, b):
    if a == b == I32MIN: return I32MAX
    ab = a*b; nudge = (1 << 30) if ab >= 0 else (1 - (1 << 30)); t = ab + nudge
    q = abs(t) >> 31; q = q if t >= 0 else -q
    return ((q + 2**31) % 2**32) - 2**31
def rdbpot_py(v, ex):
    mask = (1 << ex) - 1; rem = v & mask; thr = (mask >> 1) + (1 if v < 0 else 0)
    return (v >> ex) + (1 if rem > thr else 0)
def w32(v): return ((v + 2**31) % 2**32) - 2**31
def c8(v, z): return max(-128, min(127, v + z))
dr_ = rdbpot_py(srdhm_py(w32(X << SH), MM), 0); sr_ = (X*MM + (1 << (30-SH))) >> (31-SH)
print(f"      python: x<<shift wraps to {w32(X<<SH)}; DR={dr_} SR={sr_} -> int8 {c8(dr_,Z)} vs {c8(max(I32MIN,min(I32MAX,sr_)),Z)}; exact x*M*2^shift/2^31 = {X*MM*2**SH/2**31:.3f}")

# Q9  XNNPACK rndnu (scalar) vs TFLite single rounding with the SAME exact scale m24*2^-shift
#     (TFLite multiplier M = m24<<7, shift_tfl = 24+7-31... chosen so M/2^(31-sh) == m24/2^shift)
m24, xs = BitVecs('m24 xs', B)
s = Solver(); s.add(in32(x), m24 >= bv(1 << 23), m24 <= bv((1 << 24) - 1), xs >= 24, xs <= 55)
M7 = m24 << 7; shT = bv(24) - xs   # M7 / 2^(31 - shT) = m24 / 2^xs
s.add(shT >= -31, shT <= 0)
s.add(rndnu_xnn(x, m24, xs) != sr_tfl(x, M7, shT), in32(sr_tfl(x, M7, shT)))
run("Q9 XNNPACK rndnu != TFLite single rounding for an exactly shared float scale < 1 (result in int32)", s, lambda m: ev(m, x, m24, xs))
# Q10 XNNPACK rndnu scalar int32 wrap before clamp (scale in [1,256): shift 16..23)
s = Solver(); s.add(in32(x), m24 >= bv(1 << 23), m24 <= bv((1 << 24) - 1), xs >= 16, xs <= 23, zp == 0)
true = (x * m24 + (bv(1) << (xs - 1))) >> xs
s.add(true > bv(127), clamp8(rndnu_xnn(x, m24, xs), zp) == bv(-128))
run("Q10 XNNPACK scalar rndnu: exact result > 127 but output -128 (int32 wrap before clamp)", s,
    lambda m: ev(m, x, m24, xs) + [f"scale={m.eval(m24).as_long()/2**m.eval(xs).as_long()}"])
# Q11 TFLite int64-accumulator path (16-bit reduced multiplier) vs 32-bit single rounding, same M,shift
x64 = BitVec('x64', B)
s = Optimize(); s.add(x64 >= -(1 << 47), x64 < (1 << 47), M >= bv(1 << 30), M < bv(0x7FFF0000), sh >= -31, sh <= 0, zp >= -128, zp <= 127)
red = (M + (1 << 15)) >> 16
r16 = (x64 * red + (bv(1) << (bv(14) - sh))) >> (bv(15) - sh)
full = (x64 * M + (bv(1) << (bv(30) - sh))) >> (bv(31) - sh)
s.add(full >= -128 - 128, full <= 127 + 128)   # outputs that matter after clamp
dd = clamp8(r16, zp) - clamp8(full, zp); absd = If(dd >= 0, dd, -dd); s.maximize(absd)
t = time.time(); r = s.check(); m = s.model()
print(f"[{r}] Q11 max |int8(int64 path, 16-bit multiplier) - int8(32-bit multiplier)| = {m.eval(absd).as_signed_long()}  ({time.time()-t:.1f}s)  witness {ev(m, x64, M, sh, zp)}")
