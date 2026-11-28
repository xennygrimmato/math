#!/usr/bin/env python3
"""Integer replica of ncnn's int8 Winograd F(4x4,3x3) convolution (Tencent/ncnn e8a00891,
src/layer/x86/convolution_3x3_winograd_int8.h; same scheme in arm/, riscv/, mips/, loongarch/):
  kernel transform  conv3x3s1_winograd43_transform_kernel_tile_int8  (lines 4444-4506, short arithmetic)
  input transform   conv3x3s1_winograd43_transform_input_tile_int8   (scalar tail lines ~5100-5180, short)
  gemm              int16 x int16 products summed over input channels in int32 (dpwssd / madd)
  output transform  conv3x3s1_winograd43_transform_output_tile_int8  (scalar tail lines 6031-6130, int32)
                    then /576: scalar tail uses C integer division, SIMD paths cvt->float * (1/576) -> trunc
Every short and int is wrapped to its width.  The result is compared with the direct int8 convolution
(exact int32 sum, as in the im2col/packed int8 paths).  Inputs and weights in [-127,127]: ncnn's
float2int8 (src/layer/quantize.cpp lines 30-36) clamps to that range for activations and weights."""
import random, numpy as np
def s16(x): x &= 0xffff; return x - 65536 if x > 32767 else x
def s32(x): x &= 0xffffffff; return x - 2**32 if x > 2**31 - 1 else x
def cdiv(a, b): q = abs(a) // b; return q if a >= 0 else -q

def ktrans(g):   # g: 3x3
    tmp = [[0]*3 for _ in range(6)]
    for m in range(3):
        r0, r1, r2 = g[m]
        tmp[0][m] = s16(r0*6); tmp[1][m] = s16(-r0*4 - r1*4 - r2*4); tmp[2][m] = s16(-r0*4 + r1*4 - r2*4)
        tmp[3][m] = s16(r0 + r1*2 + r2*4); tmp[4][m] = s16(r0 - r1*2 + r2*4); tmp[5][m] = s16(r2*6)
    U = []
    for m in range(6):
        r0, r1, r2 = tmp[m]
        U += [s16(r0*6), s16(-r0*4 - r1*4 - r2*4), s16(-r0*4 + r1*4 - r2*4), s16(r0 + r1*2 + r2*4), s16(r0 - r1*2 + r2*4), s16(r2*6)]
    return U   # index m*6+n

def itrans_row(r):
    r0, r1, r2, r3, r4, r5 = r
    t12a = s16(r3 - r1*4); t12b = s16(r4 - r2*4); t34a = s16((r3 - r1)*2); t34b = s16(r4 - r2)
    return [s16(r4 + r0*4 - r2*5), s16(t12b + t12a), s16(t12b - t12a), s16(t34b + t34a), s16(t34b - t34a), s16(r5 + r1*4 - r3*5)]

def itrans(d):   # d: 6x6, d[row][col]
    tmp = [[0]*6 for _ in range(6)]
    for m in range(6):
        col = itrans_row(d[m])          # row m of the input, transformed along columns
        for k in range(6): tmp[k][m] = col[k]
    V = []
    for m in range(6): V += itrans_row(tmp[m])
    return V

def otrans(M, mode):  # M: 36 int32, index (column-transform index)*6 + (row-transform index); returns 4x4
    r = [M[6*i:6*i+6] for i in range(6)]
    tmp = [[0]*6 for _ in range(4)]
    for m in range(6):                  # pass 1: m = column-transform index, combine the 6 row-transform terms
        c = r[m]
        a = s32(c[1]+c[2]); b = s32(c[3]+c[4]); e = s32(c[1]-c[2]); f = s32(c[3]-c[4])
        t = [s32(a+b+c[0]), s32(e+f*2), s32(a+b*4), s32(e+f*8+c[5]*4)]
        if m == 5: t = [s32(v*4) for v in t]
        for k in range(4): tmp[k][m] = t[k]
    out = []
    for m in range(4):
        c = tmp[m]
        a = s32(c[1]+c[2]); b = s32(c[3]+c[4]); e = s32(c[1]-c[2]); f = s32(c[3]-c[4])
        t = [s32(a+b+c[0]), s32(e+f*2), s32(a+b*4), s32(e+f*8+c[5])]
        if mode == 'scalar': out.append([cdiv(v, 576) for v in t])
        else: out.append([int(np.trunc(np.float32(v) * np.float32(1.0/576))) for v in t])
    return out

def wino(d, g, mode='scalar'):  # d: C x 6x6, g: C x 3x3 (one output channel)
    M = [0]*36
    for c in range(len(d)):
        U = ktrans(g[c]); V = itrans(d[c])
        M = [s32(M[k] + U[k]*V[k]) for k in range(36)]
    return otrans(M, mode)

def direct(d, g):
    return [[sum(d[c][y+i][x+j]*g[c][i][j] for c in range(len(d)) for i in range(3) for j in range(3)) for x in range(4)] for y in range(4)]

rnd = random.Random(7)
ok = 0
for t in range(300):
    C = rnd.choice([1, 3, 8, 16]); d = [[[rnd.randint(-127, 127) for _ in range(6)] for _ in range(6)] for _ in range(C)]
    g = [[[rnd.randint(-127, 127) for _ in range(3)] for _ in range(3)] for _ in range(C)]
    ok += wino(d, g) == direct(d, g) and wino(d, g, 'float') == direct(d, g)
print(f"random tiles (C in {{1,3,8,16}}, values in [-127,127]): {ok}/300 identical to the direct int32 convolution (scalar and float /576)")
# bounds of the int16 intermediates over the full domain (linear forms, worst case = sum of |coeff| * 127)
import itertools
def maxabs_k():
    best = 0
    for k in range(36):   # U_k is a linear form in the 9 weights; worst case sets each weight to +-127
        coeffs = [ktrans([[1 if (i, j) == (a, b) else 0 for j in range(3)] for i in range(3)])[k] for a in range(3) for b in range(3)]
        best = max(best, 127*sum(abs(x) for x in coeffs))
    return best
def maxabs_i():
    best = 0
    for k in range(36):
        coeffs = [itrans([[1 if (i, j) == (a, b) else 0 for j in range(6)] for i in range(6)])[k] for a in range(6) for b in range(6)]
        best = max(best, 127*sum(abs(x) for x in coeffs))
    return best
mk, mi = maxabs_k(), maxabs_i()
print(f"max |U| (kernel transform) = {mk}, max |V| (input transform) = {mi}: both fit int16 (margins {32767-mk}, {32767-mi})")
print(f"max |U*V| per channel = {mk*mi}; int32 headroom of the 576-scaled result: |t| <= {2**31//576}")
# witness: C channels of constant 127 input and constant 127 weights (what float2int8 gives for a constant
# patch at the calibration maximum and an all-equal positive 3x3 filter)
for C in (25, 26, 32):
    d = [[[127]*6 for _ in range(6)] for _ in range(C)]; g = [[[127]*3 for _ in range(3)] for _ in range(C)]
    print(f"witness C={C}: direct {direct(d, g)[0][0]}, winograd43 scalar {wino(d, g)[0][0]}, float-path {wino(d, g, 'float')[0][0]}")
