#!/usr/bin/env python3
"""ncnn (Tencent/ncnn e8a00891, src/layer/x86/convolution_3x3_winograd_int8.h, winograd43 output transform,
AVX-512 path lines 5318-5323; the AVX2/SSE/scalar paths of the same function use the same float trick, see
findings.md): the int32 value X = 576*t (t = exact int8 convolution sum) is turned into t by
    cvttps_epi32( cvtepi32_ps(X) * (float)(1.0/576) )
Exhaustive check over every t with |576 t| < 2^31 (all reachable pre-division values that do not wrap):
how many t come back wrong, the smallest |t| that does, and the largest error.  Pure float32 emulation
with numpy (round-to-nearest-even conversions, IEEE single multiply, truncation)."""
import numpy as np
f = np.float32(1.0/576)
T = np.arange(-(2**31 // 576), 2**31 // 576 + 1, dtype=np.int64)
X = (T * 576).astype(np.int32)
y = np.trunc(X.astype(np.float32) * f).astype(np.int64)
bad = y != T
print(f"float32(1/576) = {float(f)!r} (exact 1/576 = {1/576!r}); below exact: {float(f) < 1/576}")
print(f"t range [{T[0]}, {T[-1]}] ({T.size} values): wrong for {int(bad.sum())} values ({100*bad.mean():.3f}%)")
if bad.any():
    b = np.abs(T[bad]); print(f"smallest |t| wrong: {int(b.min())}; max |error| = {int(np.abs(y-T)[bad].max())}")
    print("first few wrong t:", [int(v) for v in T[bad][np.argsort(np.abs(T[bad]))][:6]])
tmax = 2**31 // 576
print(f"int32 overflow of X = 576 t starts at |t| = {tmax+1} (2^31/576 = {2**31/576:.1f})")
for inch in (16, 26, 32, 64, 256):
    print(f"  inch={inch:4d}: worst-case |t| = 9*127*127*inch = {9*127*127*inch:>10d} -> {'can wrap' if 9*127*127*inch > tmax else 'fits'}")
