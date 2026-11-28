#!/usr/bin/env python3
"""Bit-precise model of the int16 part of ggml_vec_dot_q4_K_q8_K_vl256 (RVV, llama.cpp
commit 115deee8, ggml/src/ggml-cpu/arch/riscv/quants.c lines 2034-2051):
    qv  = vwmul.vv(q4, q8)            SEW 8 -> 16, exact
    vs  = vredsum.vs(qv, 0) at SEW=16  (32 elements, wraps mod 2^16; RVV spec 14.1)
    sum_1 += (int16)vs * scale        C int arithmetic
Domain: q4 in [0,15] (nibble), q8 in [-127,127] (quantize_row_q8_K_ref uses -127/max).
Queries: (1) witness that vs != exact sum; (2) largest L such that a reduction over L products
is exact for all inputs (proof by UNSAT); (3) same with q8 in [-128,127]."""
from z3 import *
import time

def model(L, q8lo, q8hi, want_wrong=True):
    s = Solver()
    q4 = [BitVec(f'q4_{i}', 8) for i in range(L)]
    q8 = [BitVec(f'q8_{i}', 8) for i in range(L)]
    for a in q4: s.add(ULE(a, 15))
    for b in q8: s.add(b >= q8lo, b <= q8hi)
    prod16 = [SignExt(8, a) * SignExt(8, b) for a, b in zip(q4, q8)]      # vwmul: exact in 16 bits
    red16 = BitVecVal(0, 16)
    for p in prod16: red16 = red16 + p                                     # vredsum at SEW=16
    exact32 = BitVecVal(0, 32)
    for a, b in zip(q4, q8): exact32 = exact32 + SignExt(24, a) * SignExt(24, b)
    s.add(SignExt(16, red16) != exact32)
    return s, q4, q8, red16, exact32

t = time.time()
s, q4, q8, red, ex = model(32, -127, 127)
r = s.check(); print("L=32, q8 in [-127,127]: wrong result possible?", r, f"{time.time()-t:.2f}s")
if r == sat:
    m = s.model()
    a = [m.eval(x).as_long() for x in q4]; b = [m.eval(x).as_signed_long() for x in q8]
    print("  witness q4 =", a); print("  witness q8 =", b)
    e = sum(x*y for x, y in zip(a, b)); w = ((e + 32768) % 65536) - 32768
    print(f"  exact = {e}, kernel int16 = {w}")
# canonical witness
e = 32*15*127; print(f"canonical witness q4=15, q8=127 (all 32): exact {e}, int16 {((e+32768)%65536)-32768}")
for lo in (-127, -128):
    best = None
    for L in range(1, 33):
        s, *_ = model(L, lo, 127)
        if s.check() == unsat: best = L
        else: break
    print(f"q8 in [{lo},127]: longest exact int16 reduction = {best} products (UNSAT certificate for L={best}, SAT for L={best+1})")
