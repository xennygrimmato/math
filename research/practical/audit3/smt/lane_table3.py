#!/usr/bin/env python3
"""z3 lane-bound certificates for audit 3 (ncnn e8a00891, MNN 73d5297b).  Same model as
audit2/smt/lane_table2.py: n products a*b summed in one 16-bit lane, a in [alo,ahi], b in [blo,bhi];
z3 looks for an input that leaves [-32768, 32767].  UNSAT = SAFE; SAT = a witness exists (printed).
For x86 maddubs the pair is computed with signed saturation, so 'leaves the range' = 'saturates'.
Domains (where the code guarantees them):
  ncnn: every float2int8 variant clamps to [-127,127] (x86_usability.h 190-196, 334-357, 359-389, 1195-1234,
        2067-2080; arm_usability.h 7-13, 31-53, 336-349; riscv_usability.h 11-44; loongarch 339-499;
        mips 279-326); ncnn2int8 weights use the same clamp.  Zero padding.
  MNN: 8-bit asymmetric weights [-128,127] (IDSTEncoder.hpp 113/313 with clampMin = -128,
        WeightQuantAndCoding.cpp 164-167; llmexport torch_utils.py 67-78); asymmetric dynamic activations
        [-128,127] (CommonOptFunction.cpp 417-462, 584-590); calibration-tool activations [-127,127]
        (tools/quantization/calibration.cpp 1184-1185); 7-bit weights for x86 Fast (nbits <= 7,
        ConvInt8TiledExecutor.cpp 1184-1190) taken as [-64,63]; int4 weights unpacked to [0,15]."""
from z3 import *
T = [
 # ncnn
 ("ncnn ARM vmull_s8+vmlal_s8 / smull+smlal2 .8h (all int8 gemm/conv/rnn, no-dotprod and ARMv7)", 2, (-127,127), (-127,127)),
 ("ncnn LoongArch vmulwev_h_b+vmaddwod_h_b (gemm_int8, gemm_wq_int8)", 2, (-127,127), (-127,127)),
 ("ncnn MIPS __msa_dotp_s_h (gemm_int8, gemm_wq_int8)", 2, (-127,127), (-127,127)),
 ("ncnn ARM/x86/RVV/LA/MIPS single product in int16 (vmull_s8->vaddw, mullo_epi16, vwmul_vv_i16, vmul_h, mulv_h)", 1, (-127,127), (-127,127)),
 ("ncnn x86 VNNI dpbusd with B+127 (u8 [0,254] x s8), 4 products into int32 (no 16-bit stage)", 0, (0,0), (0,0)),
 # MNN
 ("MNN ARM 16x4_Unit (arm64 smull+smlal2, arm32 vmull.s8+vmlal.s8), asym weights x asym acts", 2, (-128,127), (-128,127)),
 ("MNN ARM 16x4_Unit, one operand clamped to >= -127 (proposed fix / calibration-tool models)", 2, (-127,127), (-128,127)),
 ("MNN ARM 16x4_w4_Unit (int4 weights [0,15]) x asym acts", 2, (0,15), (-128,127)),
 ("MNN ARM Gemmint8to32_8x4 (TFQuantizedConv2D; weight -128 rewritten to -127, line 234-237)", 2, (-127,127), (-128,127)),
 ("MNN AVX2 _Unit_Fast maddubs pair, u8 acts [0,255] x 7-bit weights [-64,63]", 2, (0,255), (-64,63)),
 ("MNN AVX2 _Unit_Fast maddubs pair if weights were full 8-bit (nbits guard removed)", 2, (0,255), (-128,127)),
 ("MNN AVX-512 NO_VNNI 4_4_64 (alternate bytes zeroed: one product per maddubs lane)", 1, (0,255), (-128,127)),
 ("MNN AVX-512 NO_VNNI 4_4_64_7bit maddubs pair, 7-bit weights", 2, (0,255), (-64,63)),
 ("MNN AVX2/SSE _w4 maddubs pair, u8 acts x int4 weights [0,15]", 2, (0,255), (0,15)),
 ("MNN RVV 16x4_Unit vwmul_vv_i16 then vwredsum (one product per lane)", 1, (-128,127), (-128,127)),
]
print("| kernel | n | a | b | exact range | verdict | margin / witness |\n|---|---|---|---|---|---|---|")
for (kid, n, (alo, ahi), (blo, bhi)) in T:
    if n == 0:
        print(f"| {kid} | - | - | - | int32 only | SAFE (no 16-bit stage) | - |"); continue
    s = Solver()
    a = [Int(f'a{i}') for i in range(n)]; b = [Int(f'b{i}') for i in range(n)]
    for v in a: s.add(v >= alo, v <= ahi)
    for v in b: s.add(v >= blo, v <= bhi)
    tot = Sum([x*y for x, y in zip(a, b)])
    s.add(Or(tot > 32767, tot < -32768))
    r = s.check()
    pr = [alo*blo, alo*bhi, ahi*blo, ahi*bhi]; hi = n*max(pr); lo = n*min(pr)
    if r == unsat:
        print(f"| {kid} | {n} | [{alo},{ahi}] | [{blo},{bhi}] | [{lo},{hi}] | SAFE (z3 UNSAT) | {min(32767-hi, lo+32768)} |")
    else:
        m = s.model(); wa = [m[x].as_long() for x in a]; wb = [m[x].as_long() for x in b]
        print(f"| {kid} | {n} | [{alo},{ahi}] | [{blo},{bhi}] | [{lo},{hi}] | UNSAFE (z3 SAT) | a={wa} b={wb} sum={sum(x*y for x,y in zip(wa,wb))} |")
# uniqueness of the MNN witness: the only overflowing 2-product lane with both operands in [-128,127]
s = Solver(); a0, a1, b0, b1 = Ints('a0 a1 b0 b1')
for v in (a0, a1, b0, b1): s.add(v >= -128, v <= 127)
s.add(Or(a0*b0 + a1*b1 > 32767, a0*b0 + a1*b1 < -32768))
s.add(Not(And(a0 == -128, a1 == -128, b0 == -128, b1 == -128)))
print(f"\nMNN 2-product lane, operands in [-128,127]: overflow other than all four = -128? {s.check()} (unsat = no)")
