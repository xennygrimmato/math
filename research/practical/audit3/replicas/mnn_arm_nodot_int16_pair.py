#!/usr/bin/env python3
"""MNN (alibaba/MNN 73d5297b) ARMv8.0/ARMv7 int8 GEMM without dotprod: int16 wrap for asymmetric int8.

Kernel  source/backend/cpu/arm/arm64/MNNGemmInt8AddBiasScale_16x4_Unit.S lines 155-171, 216-234:
          smull  v8.8h, v0.8b, v4.8b        ; lanes 0..7: w[i]*a[i]          (exact, |.| <= 16384)
          smlal2 v8.8h, v0.16b, v4.16b      ; lanes 0..7: += w[i+8]*a[i+8]   (16-bit, wraps)
          sadalp v16.4s, v8.8h              ; widen pairs of lanes into int32
        (arm32/MNNGemmInt8AddBiasScale_16x4_Unit.S: same scheme, vmull.s8/vmlal.s8/vpadal.s16)
        The C reference in compute/Int8FunctionsOpt.cpp 1568-1615 (non-NEON builds) sums in int32.
Weights source/core/IDSTEncoder.hpp 113/313: q = clamp(round((w-min)/alpha) + clampMin), clampMin = -128 for
        8-bit asymmetric (tools/converter/source/common/WeightQuantAndCoding.cpp 164-167, 193-203).
Acts    compute/CommonOptFunction.cpp 584-590 (MNNAsyQuantInfo_FP32) and 417-462 (MNNAsyQuantFunc, ARM branch):
        qscale = 255/(max-min), qbias = roundf(-min*255/(max-min)) - 128, q = clamp(round(x*qscale+qbias), -128, 127).
        Used for every decode step (inputPlane == 1 -> mUseBatchQuan = false, ConvInt8TiledExecutor.cpp 2413).
A lane wraps iff w[i]*a[i] + w[i+8]*a[i+8] > 32767, i.e. only when all four bytes are -128 (sum 32768).
The pairing (i, i+8) is inside a 16-byte K chunk of the packed layout; the witness below makes every byte but one
in the chunk equal to the minimum, so it does not depend on how the packer orders K inside the chunk."""
import numpy as np
def s16(x): return ((np.asarray(x, dtype=np.int64) + 32768) % 65536) - 32768

def quant_w_asym8(w):                     # one (oc, block)
    mn, mx = float(w.min()), float(w.max()); alpha = np.float32((mx - mn) / 255.0)
    q = np.round((w.astype(np.float32) - np.float32(mn)) / alpha) + (-128)
    return np.clip(q, -128, 127).astype(np.int64)

def quant_a_asym(x):                      # one row (per token)
    mn, mx = np.float32(x.min()), np.float32(x.max())
    qscale = np.float32(255.0) / (mx - mn); qbias = np.float32(np.round(-mn * np.float32(255.0) / (mx - mn))) - np.float32(128)
    return np.clip(np.round(x.astype(np.float32) * qscale + qbias), -128, 127).astype(np.int64)

def kernel_dot(qw, qa):                   # ARM no-dotprod lane arithmetic, K multiple of 16
    w = qw.reshape(-1, 16); a = qa.reshape(-1, 16)
    lanes = s16(s16(w[:, :8] * a[:, :8]) + w[:, 8:] * a[:, 8:])
    return int(lanes.sum()), int((w[:, :8] * a[:, :8] + w[:, 8:] * a[:, 8:] > 32767).sum())

# --- one-chunk witness (K = 16) with float inputs the MNN quantisers turn into the critical bytes
w = np.array([-1.0] * 15 + [1.0], dtype=np.float32)     # weight block: min -1 everywhere but one element
x = np.array([0.0] * 15 + [1.0], dtype=np.float32)      # activations after ReLU: zeros and one positive value
qw, qa = quant_w_asym8(w), quant_a_asym(x)
exact = int((qw * qa).sum()); kern, nw = kernel_dot(qw, qa)
print(f"witness K=16: qw = {qw.tolist()}\n              qa = {qa.tolist()}")
print(f"  exact int32 dot {exact}, ARM no-dotprod kernel {kern} (wrapped lanes {nw}, error {kern - exact} = {nw} x -65536)")
# dequantised effect for this witness: y = sum (alpha_w*qw + b_w)(s_a*qa + b_a) is formed from the int dot plus
# kernel sums; the int dot enters with weight alpha_w*s_a, so the float output error is (kern-exact)*alpha_w*s_a.
aw = (1.0 - (-1.0)) / 255.0; sa = (1.0 - 0.0) / 255.0
print(f"  float output error {(kern - exact) * aw * sa:.4f} (true output sum(w*x) = {float((w * x).sum()):.4f})")

# --- random trials: Gaussian weights per output row (one block per row), ReLU activations, K = 4096
rng = np.random.default_rng(1)
for K, trials in ((4096, 2000), (1024, 4000)):
    bad = 0; lanes_bad = 0
    for _ in range(trials):
        wf = rng.standard_normal(K).astype(np.float32)
        xf = np.maximum(rng.standard_normal(K), 0).astype(np.float32)
        kq, n = kernel_dot(quant_w_asym8(wf), quant_a_asym(xf)); bad += n > 0; lanes_bad += n
    print(f"K={K}: ReLU acts, Gaussian weights: {bad}/{trials} dot products wrong ({lanes_bad} wrapped lanes)")
# weights with ties at the block minimum (e.g. a pruned/clipped layer whose minimum value repeats)
bad = 0
for _ in range(2000):
    wf = np.clip(rng.standard_normal(4096), -2.0, None).astype(np.float32)  # clipped at -2 -> many ties at min
    xf = np.maximum(rng.standard_normal(4096), 0).astype(np.float32)
    bad += kernel_dot(quant_w_asym8(wf), quant_a_asym(xf))[1] > 0
print(f"K=4096: weights clipped below at -2 (2.3% at the minimum), ReLU acts: {bad}/2000 dot products wrong")

# --- weights already on a low-bit grid (e.g. ternary / QAT checkpoints re-exported with 8-bit asymmetric
#     weight quantisation): the block minimum repeats, so many weight bytes are -128
def silu(v): return v / (1 + np.exp(-v))
cases = {
    "ternary weights, ReLU acts": (lambda K: rng.integers(-1, 2, K).astype(np.float32), lambda K: np.maximum(rng.standard_normal(K), 0)),
    "ternary weights, SiLU acts": (lambda K: rng.integers(-1, 2, K).astype(np.float32), lambda K: silu(rng.standard_normal(K))),
    "4-bit-grid weights, ReLU acts": (lambda K: rng.integers(-8, 8, K).astype(np.float32), lambda K: np.maximum(rng.standard_normal(K), 0)),
    "Gaussian weights, SiLU acts": (lambda K: rng.standard_normal(K), lambda K: silu(rng.standard_normal(K))),
    "ternary weights, Gaussian acts": (lambda K: rng.integers(-1, 2, K).astype(np.float32), lambda K: rng.standard_normal(K)),
}
for name, (fw, fx) in cases.items():
    bad = 0; relerr = []
    for _ in range(500):
        wf = fw(4096).astype(np.float32); xf = fx(4096).astype(np.float32)
        qw, qa = quant_w_asym8(wf), quant_a_asym(xf)
        k, n = kernel_dot(qw, qa); e = int((qw * qa).sum())
        bad += n > 0
    nm = (quant_a_asym(fx(4096).astype(np.float32)) == -128).mean()
    print(f"K=4096 {name}: {bad}/500 dot products wrong; share of activation bytes = -128: {nm:.3f}")
