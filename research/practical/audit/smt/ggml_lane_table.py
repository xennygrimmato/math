#!/usr/bin/env python3
"""Lane-bound certificates for the integer SIMD dot kernels audited by hand (llama.cpp 115deee8,
bitnet.cpp 0b341e58).  Each entry is the worst-case int16 (or saturating-pair) intermediate as
read from the source: `n` products a*b accumulated in one 16-bit lane (wrapping, or saturating
for maddubs pairs) with a in [alo,ahi], b in [blo,bhi], plus an optional extra 16-bit term
(e.g. subtracted bsums) in [elo,ehi].  z3 searches for an input that leaves the int16 range:
UNSAT = SAFE (the margin is the distance of the exact max to 32767), SAT = UNSAFE (witness).
Activations: llama.cpp quantisers emit [-127,127] (quantize_row_q8_0/q8_1/q8_K ref and all arch
variants, iscale = +-127/amax); the format permits -128, so 'b128' entries recheck with -128.
Weights: the full byte range the format admits (any GGUF), not only what the quantiser emits."""
from z3 import *
import sys
T = [
 # id, location, arch, format, n, (alo,ahi), (blo,bhi), (elo,ehi), note
 ("x86 Q1_0", "arch/x86/quants.c:569-604", "AVX2/AVX/SSSE3", "Q1_0", 2, (1,1), (-127,127), (0,0), "maddubs(1, +-y) pair"),
 ("x86 Q2_0", "arch/x86/quants.c:719-733", "AVX2", "Q2_0", 2, (0,3), (-128,127), (-256,256), "maddubs(v,y) - maddubs(1,y)"),
 ("x86 Q4_0 AVX2", "arch/x86/quants.c:800-821", "AVX2", "Q4_0", 2, (0,8), (-127,127), (0,0), "sign trick |x|<=8"),
 ("x86 Q4_0 AVX", "arch/x86/quants.c:824-849", "AVX", "Q4_0", 4, (0,8), (-127,127), (0,0), "two maddubs added in int16"),
 ("x86 Q4_1/Q5_1", "arch/x86/quants.c:957-988,1321-1343", "AVX2/AVX", "Q4_1/Q5_1", 2, (0,31), (-128,127), (0,0), "maddubs(u<=31, y)"),
 ("x86 Q5_0", "arch/x86/quants.c:1241-1261", "AVX2/AVX", "Q5_0", 2, (0,16), (-127,127), (0,0), "sign trick |x|<=16"),
 ("x86 Q8_0", "arch/x86/quants.c:1407-1422", "AVX2/AVX", "Q8_0", 2, (0,128), (-127,127), (0,0), "sign trick, weight byte -128 allowed"),
 ("x86 Q8_0 (y=-128)", "arch/x86/quants.c:122-133", "AVX2", "Q8_0", 2, (0,128), (-128,127), (0,0), "pair bound only; sign(y=-128) itself is wrong, see primitives.log"),
 ("x86 MXFP4/NVFP4", "arch/x86/quants.c:1017-1143", "AVX2/AVX", "MXFP4/NVFP4", 2, (0,12), (-127,127), (0,0), "kvalues_fp4 |v|<=12"),
 ("x86 IQ4_NL/IQ4_XS", "arch/x86/quants.c:4002-4190", "AVX2/AVX", "IQ4_NL/XS", 2, (0,127), (-127,127), (0,0), "kvalues_iq4nl in [-127,113], sign trick"),
 ("x86 IQ2_*", "arch/x86/quants.c:2742-3340", "AVX2/AVX", "IQ2_XXS/XS/S", 2, (0,43), (-127,127), (0,0), "grid bytes 8..43"),
 ("x86 IQ3_*", "arch/x86/quants.c:3342-3675", "AVX2/AVX", "IQ3_XXS/S", 2, (0,62), (-127,127), (0,0), "grid bytes 1..62"),
 ("x86 TQ1_0", "arch/x86/quants.c:1470-1577", "AVX2", "TQ1_0", 16, (0,2), (-127,127), (-2032,2032), "8 maddubs (16 products) + bsum"),
 ("x86 TQ2_0", "arch/x86/quants.c:1602-1643", "AVX2", "TQ2_0", 16, (0,3), (-127,127), (-2032,2032), "8 maddubs + bsum; code 3 allowed by format"),
 ("x86 Q2_K", "arch/x86/quants.c:1668-1728", "AVX2/AVX", "Q2_K", 2, (0,3), (-127,127), (0,0), "maddubs then madd(scale<=15)"),
 ("x86 Q3_K", "arch/x86/quants.c:1933-1946", "AVX2/AVX", "Q3_K", 2, (0,3), (-127,127), (-1016,1016), "maddubs(q3l) - maddubs(q3h in {0,4})"),
 ("x86 Q4_K", "arch/x86/quants.c:2120-2297", "AVX2/AVX", "Q4_K", 2, (0,15), (-127,127), (0,0), "maddubs then madd(scale)"),
 ("x86 Q5_K", "arch/x86/quants.c:2298-2507", "AVX2/AVX", "Q5_K", 2, (0,31), (-127,127), (0,0), "maddubs then madd(scale)"),
 ("x86 Q6_K", "arch/x86/quants.c:2565-2579", "AVX2/AVX", "Q6_K", 2, (0,63), (-127,127), (0,0), "maddubs(q6<=63), -32*bsum in int32"),
 ("x86 repack Q4_K gemv/gemm", "arch/x86/repack.cpp:1625-1649,2366-2393", "AVX2/AVX512", "Q4_K", 16, (0,15), (-127,127), (0,0), "8 maddubs added in int16"),
 ("x86 repack Q4_K (y=-128)", "arch/x86/repack.cpp:1625-1649", "AVX2/AVX512", "Q4_K", 16, (0,15), (-128,127), (0,0), "robustness: still fits"),
 ("x86 repack Q2_K", "arch/x86/repack.cpp:1925-1985", "AVX2/AVX512", "Q2_K", 8, (0,3), (-127,127), (0,0), "4 maddubs added in int16"),
 ("ARM TQ1_0 no-dotprod", "arch/arm/quants.c:1706-1791", "NEON v8.0", "TQ1_0", 32, (0,2), (-127,127), (-4064,4064), "vmlal_s8 x16 per acc, sum0+sum1 - bsums"),
 ("ARM TQ2_0 no-dotprod", "arch/arm/quants.c:1871-1902", "NEON v8.0", "TQ2_0", 32, (0,3), (-127,127), (-4064,4064), "vmlal_s8 x16 per acc, sum0+sum1 - bsums"),
 ("ARM repack Q4_0 4x8 no-dotprod", "arch/arm/repack.cpp:418-450,3130-3177", "NEON v8.0", "Q4_0", 8, (-8,7), (-127,127), (0,0), "4 vmlal per lane + vpaddq_s16 pair"),
 ("ARM repack Q8_0 4x8 no-dotprod", "arch/arm/repack.cpp:2064-2087,5815-5838", "NEON v8.0", "Q8_0", 2, (-128,127), (-127,127), (0,0), "vmull+vmlal then vpadal"),
 ("ARM vdotq emulation", "ggml-cpu-impl.h:310-315", "NEON v8.0", "all", 1, (-128,127), (-128,127), (0,0), "vmull_s8 then vpaddl (exact)"),
 ("LoongArch lasx_madd_h_b", "arch/loongarch/quants.c:303-308", "LASX", "Q8_0 etc", 2, (-128,127), (-127,127), (0,0), "signed x signed pair, wrapping add"),
 ("POWER mule+mulo pair", "arch/powerpc/quants.c:188-2266", "VSX", "all", 2, (-127,127), (-127,127), (0,0), "worst format IQ4_NL"),
 ("POWER Q5_0", "arch/powerpc/quants.c:394-397", "VSX", "Q5_0", 4, (-16,15), (-127,127), (0,0), "two pairs added"),
 ("s390 Q3_K", "arch/s390/quants.c:846-864", "VXE", "Q3_K", 2, (-4,3), (-127,127), (0,0), "vec_meadd/moadd pair"),
 ("RVV IQ4_NL vl256", "arch/riscv/quants.c:5578-5581", "RVV>=256", "IQ4_NL", 2, (-127,127), (-127,127), (0,0), "vwmul + vwmacc i16"),
 ("RVV TQ2_0", "arch/riscv/quants.c:6337-6438", "RVV", "TQ2_0", 4, (-1,2), (-127,127), (0,0), "4 vwmacc i16"),
 ("RVV repack Q4_K 16x1", "arch/riscv/repack.cpp:338-345", "RVV 256", "Q4_K", 16, (0,15), (-127,127), (0,0), "16 vwmacc_vx i16 (split in two halves)"),
 ("RVV repack Q4_0 16x1", "arch/riscv/repack.cpp:238-246", "RVV 256", "Q4_0", 16, (-8,7), (-127,127), (0,0), "16 vwmacc_vx i16"),
 ("RVV Q4_K vl256", "arch/riscv/quants.c:2034-2051", "RVV>=256", "Q4_K", 32, (0,15), (-127,127), (0,0), "vredsum.vs at SEW=16 over 32 products"),
 ("bitnet TL1 (BK<=128)", "preset_kernels/*/bitnet-lut-kernels-tl1.h", "NEON", "TL1", 64, (-1,1), (-254,254), (0,0), "64 LUT values (+-b0+-b1) per int16 lane"),
 ("bitnet TL2 (BK<=192)", "preset_kernels/*/bitnet-lut-kernels-tl2.h", "AVX2", "TL2", 64, (-1,1), (-381,381), (0,0), "64 LUT values (+-b0+-b1+-b2) per lane"),
]
w = sys.stdout.write
w("| kernel | source (llama.cpp 115deee8 unless noted) | arch | n | a | b | extra | exact range | verdict | margin |\n|---|---|---|---|---|---|---|---|---|---|\n")
for (kid, loc, arch, fmt, n, (alo, ahi), (blo, bhi), (elo, ehi), note) in T:
    s = Solver()
    a = [Int(f'a{i}') for i in range(n)]; b = [Int(f'b{i}') for i in range(n)]; e = Int('e')
    for v in a: s.add(v >= alo, v <= ahi)
    for v in b: s.add(v >= blo, v <= bhi)
    s.add(e >= elo, e <= ehi)
    tot = Sum([x*y for x, y in zip(a, b)]) + e
    s.add(Or(tot > 32767, tot < -32768))
    r = s.check()
    prods = [alo*blo, alo*bhi, ahi*blo, ahi*bhi]
    hi = n * max(prods) + ehi; lo = n * min(prods) + elo
    mx = f"[{lo},{hi}]"
    if r == unsat: verdict, margin = "SAFE (z3 UNSAT)", str(min(32767 - hi, lo + 32768))
    else:
        m = s.model(); verdict = "UNSAFE (z3 witness)"; margin = f"exceeds by {max(hi-32767, -32768-lo)}"
    w(f"| {kid} | {loc} | {arch} | {n} | [{alo},{ahi}] | [{blo},{bhi}] | [{elo},{ehi}] | {mx} | {verdict} | {margin} |\n")
