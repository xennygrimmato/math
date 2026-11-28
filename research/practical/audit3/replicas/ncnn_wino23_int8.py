#!/usr/bin/env python3
"""Exact integer replica of ncnn's int8 Winograd F(2x2,3x3) convolution, Tencent/ncnn e8a00891,
src/layer/x86/convolution_3x3_winograd_int8.h:
  kernel transform  conv3x3s1_winograd23_transform_kernel_tile_int8   lines 3226-3280 (short)
  input transform   conv3x3s1_winograd23_transform_input_tile_int8    scalar tail 3730-3790 (short)
  gemm              int16 x int16 summed in int32 (madd_epi16 / dpwssd), wrapping
  output transform  conv3x3s1_winograd23_transform_output_tile_int8   scalar tail 4240-4290 (int), then >> 2
                    (SIMD: _mm*_srai_epi32(.., 2), lines 3864, 3984, 4128)
Every short and int wraps.  Inputs and weights in [-127,127] (ncnn float2int8 clamps; zero padding).
Checks: (1) random tiles vs the direct int32 convolution, (2) exact maxima of |U|, |V| and of the
per-channel products, (3) the inch at which the 4-scaled result first wraps, with a witness."""
import random
def s16(x): x &= 0xffff; return x - 65536 if x > 32767 else x
def s32(x): x &= 0xffffffff; return x - 2**32 if x > 2**31 - 1 else x

def ktrans(g):
    tmp = [[0]*3 for _ in range(4)]
    for m in range(3):
        r0, r1, r2 = g[m]
        tmp[0][m] = s16(r0*2); tmp[1][m] = s16(r0+r1+r2); tmp[2][m] = s16(r0-r1+r2); tmp[3][m] = s16(r2*2)
    U = []
    for m in range(4):
        r0, r1, r2 = tmp[m]
        U += [s16(r0*2), s16(r0+r1+r2), s16(r0-r1+r2), s16(r2*2)]
    return U                       # index m*4+n

def itrans(d):                     # d[row][col], 4x4
    tmp = [[0]*4 for _ in range(4)]
    for m in range(4):
        r0, r1, r2, r3 = d[m]
        tmp[0][m] = s16(r0-r2); tmp[1][m] = s16(r1+r2); tmp[2][m] = s16(r2-r1); tmp[3][m] = s16(r3-r1)
    V = []
    for m in range(4):
        r0, r1, r2, r3 = tmp[m]
        V += [s16(r0-r2), s16(r1+r2), s16(r2-r1), s16(r3-r1)]
    return V

def otrans(M):                     # M[16] int32 laid out as r0..r3 blocks of 4 (r_k[m] = M[4*m+k])
    tmp = [[0]*4 for _ in range(2)]
    for m in range(4):
        r = [M[4*m + k] for k in range(4)]
        tmp[0][m] = s32(r[0]+r[1]+r[2]); tmp[1][m] = s32(r[1]-r[2]+r[3])
    out = []
    for m in range(2):
        t = tmp[m]
        a = s32(t[0]+t[1]+t[2]); b = s32(t[1]-t[2]+t[3])
        out.append([a >> 2, b >> 2])
    return out

def wino(d, g):
    M = [0]*16
    for c in range(len(d)):
        U = ktrans(g[c]); V = itrans(d[c])
        M = [s32(M[k] + U[k]*V[k]) for k in range(16)]
    return otrans(M)

def direct(d, g):
    return [[sum(d[c][y+i][x+j]*g[c][i][j] for c in range(len(d)) for i in range(3) for j in range(3)) for x in range(2)] for y in range(2)]

rnd = random.Random(23)
ok = 0
for t in range(2000):
    C = rnd.choice([1, 2, 5, 9, 16])
    d = [[[rnd.randint(-127, 127) for _ in range(4)] for _ in range(4)] for _ in range(C)]
    g = [[[rnd.randint(-127, 127) for _ in range(3)] for _ in range(3)] for _ in range(C)]
    # the replica must match the direct convolution element for element; index layout is checked here
    ok += wino(d, g) == direct(d, g)
print(f"random tiles: {ok}/2000 identical to direct int32 convolution")

def lin_max(f, shape, k):
    coeffs = []
    for idx in range(shape[0]*shape[1]):
        a, b = divmod(idx, shape[1])
        e = [[1 if (i, j) == (a, b) else 0 for j in range(shape[1])] for i in range(shape[0])]
        coeffs.append(f(e)[k])
    return 127*sum(abs(x) for x in coeffs)
mU = [lin_max(ktrans, (3, 3), k) for k in range(16)]
mV = [lin_max(itrans, (4, 4), k) for k in range(16)]
print(f"max|U| = {max(mU)} (int16 margin {32767-max(mU)}), max|V| = {max(mV)} (margin {32767-max(mV)})")
pk = max(u*v for u, v in zip(mU, mV))
print(f"max per-channel |U_k V_k| = {pk}; M_k itself wraps from inch > {2**31//pk}")
print(f"output is exact iff |4t| < 2^31 (wrapping int32 arithmetic is exact mod 2^32, then >>2 of a multiple of 4):")
print(f"  |t| <= 145161*inch  ->  exact for inch <= {(2**31-1)//4//145161}; direct path exact for inch <= {(2**31-1)//145161}")
for C in (3698, 3699):
    d = [[[127]*4 for _ in range(4)]]*C; g = [[[127]*3 for _ in range(3)]]*C
    print(f"witness inch={C} all 127: direct {direct(d, g)[0][0]}, winograd23 {wino(d, g)[0][0]}")
