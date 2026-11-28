#!/usr/bin/env python3
"""z3 lane-bound certificates for kernels read line by line in audit 2 (llama.cpp 115deee8 unless noted).
Same model as audit/smt/ggml_lane_table.py: n products a*b accumulated in one 16-bit lane (two's-complement
wrap, or a saturating pair for x86 maddubs / WASM relaxed dot lowered to pmaddubsw), a in [alo,ahi],
b in [blo,bhi], plus an optional extra term; z3 looks for an input that leaves [-32768, 32767].
UNSAT = no int16 lane can leave its range (SAFE, margin = distance of the exact extreme to the limit).
Activation domain b: llama.cpp q8_0/q8_1/q8_K quantisers (ref and RVV/x86/WASM variants) give [-127,127];
the RVV quantize_row_q8_K (arch/riscv/quants.c 122-216) uses iscale = -127/max and vnclip, also [-127,127].
ncnn: float2int8 (src/layer/quantize.cpp 30-36) clamps to [-127,127]."""
from z3 import *
T = [
 ("RVV Q4_K vl128 asm (2 per lane)", "arch/riscv/quants.c:1900-1939", 2, (0,15), (-127,127), (0,0)),
 ("RVV Q4_K vl128 mins (bsum pairs)", "arch/riscv/quants.c:1832-1836", 1, (1,1), (-4064,4064), (0,0)),
 ("RVV Q3_K vl256/512/1024 (1 per lane)", "arch/riscv/quants.c:1333-1336,1456-1459,1574-1577", 1, (-4,3), (-127,127), (0,0)),
 ("RVV Q6_K vl512/1024 (1 per lane)", "arch/riscv/quants.c:2587-2590,2687-2690", 1, (-32,31), (-127,127), (0,0)),
 ("RVV IQ1_S all VLEN (1 per lane, grid in {-1,0,1})", "arch/riscv/quants.c:2747-3134", 1, (-1,1), (-127,127), (0,0)),
 ("RVV IQ1_M all VLEN (1 per lane, grid and delta)", "arch/riscv/quants.c:3161-3717", 1, (-1,1), (-127,127), (0,0)),
 ("RVV IQ2_S/IQ2_XS/IQ2_XXS (1 per lane, |grid|<=43)", "arch/riscv/quants.c:3754-4779", 1, (-43,43), (-127,127), (0,0)),
 ("RVV IQ3_S vl128..512 (vwmulsu, grid<=15)", "arch/riscv/quants.c:4800-5078", 1, (1,15), (-127,127), (0,0)),
 ("RVV IQ3_XXS all VLEN (1 per lane, |grid|<=62)", "arch/riscv/quants.c:5099-5455", 1, (-62,62), (-127,127), (0,0)),
 ("RVV IQ4_XS vl128..1024 (1 per lane)", "arch/riscv/quants.c:5608-5948", 1, (-127,113), (-127,127), (0,0)),
 ("RVV TQ1_0 vl128 (16 per lane after sumb adds)", "arch/riscv/quants.c:5995-6067", 16, (-1,1), (-127,127), (0,0)),
 ("RVV TQ1_0 vl256/vl512 (<=10 per lane)", "arch/riscv/quants.c:6074-6279", 10, (-1,1), (-127,127), (0,0)),
 ("RVV Q1_0 vwredsum i8->i16 (32 terms)", "arch/riscv/quants.c:484-561", 32, (-1,1), (-127,127), (0,0)),
 ("RVV quantize_row_q8_K bsums (16 int8 -> i16)", "arch/riscv/quants.c:192-206", 16, (1,1), (-127,127), (0,0)),
 ("x86 IQ1_S/IQ1_M mul_add_epi8 pair", "arch/x86/quants.c:3719-3721,3877-3881", 2, (0,1), (-127,127), (0,0)),
 ("x86 IQ1_M delta maddubs(1, +-q8) pair", "arch/x86/quants.c:3879-3880", 2, (1,1), (-127,127), (0,0)),
 ("x86 repack q8_K_4x8 bsums (16 terms)", "arch/x86/repack.cpp:471-503", 16, (1,1), (-127,127), (0,0)),
 ("x86 repack IQ4_NL 8x8 mul_sum_i8_pairs", "arch/x86/repack.cpp:134-176", 2, (0,127), (-127,127), (0,0)),
 ("WASM relaxed dot, Q6_K (q6<=63), pmaddubsw lowering", "arch/wasm/quants.c:1425-1432", 2, (0,63), (-127,127), (0,0)),
 ("WASM relaxed dot, Q5_K/Q5_0/Q5_1 (<=31)", "arch/wasm/quants.c:515-518,625-626,1297-1323", 2, (0,31), (-127,127), (0,0)),
 ("WASM relaxed dot, Q4_0/Q4_K (<=15)", "arch/wasm/quants.c:272-318,1137-1167", 2, (0,15), (-127,127), (0,0)),
 ("WASM relaxed dot, Q3_K (<=7), Q2_K (<=3)", "arch/wasm/quants.c:816-817,947-948", 2, (0,7), (-127,127), (0,0)),
 ("WASM Q8_0 relaxed dot (|x|<=127 when x != -128)", "arch/wasm/quants.c:704-705", 2, (0,127), (-127,127), (0,0)),
]
print("| kernel | source | n | a | b | exact range | verdict | margin |\n|---|---|---|---|---|---|---|---|")
for (kid, loc, n, (alo, ahi), (blo, bhi), (elo, ehi)) in T:
    s = Solver()
    a = [Int(f'a{i}') for i in range(n)]; b = [Int(f'b{i}') for i in range(n)]; e = Int('e')
    for v in a: s.add(v >= alo, v <= ahi)
    for v in b: s.add(v >= blo, v <= bhi)
    s.add(e >= elo, e <= ehi)
    tot = Sum([x*y for x, y in zip(a, b)]) + e
    s.add(Or(tot > 32767, tot < -32768))
    r = s.check()
    pr = [alo*blo, alo*bhi, ahi*blo, ahi*bhi]; hi = n*max(pr) + ehi; lo = n*min(pr) + elo
    v = "SAFE (z3 UNSAT)" if r == unsat else "UNSAFE (z3 SAT)"
    m = str(min(32767 - hi, lo + 32768)) if r == unsat else f"exceeds by {max(hi-32767, -32768-lo)}"
    print(f"| {kid} | {loc} | {n} | [{alo},{ahi}] | [{blo},{bhi}] | [{lo},{hi}] | {v} | {m} |")
