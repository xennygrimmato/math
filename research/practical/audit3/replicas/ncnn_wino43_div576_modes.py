#!/usr/bin/env python3
"""ncnn int8 Winograd F(4,3): float division by 576 per architecture, exhaustive over every t with
|576 t| < 2^31 (X = 576 t is the exact pre-division value when nothing wraps).
  x86   cvttps(cvtdq2ps(X) * f32(1/576))           truncation          x86/...winograd_int8.h 5318-5323
  arm   vcvtq_s32_f32(vmulq_f32(vcvtq_f32_s32(X)))  truncation          arm/...winograd_int8.h 5068-5077
  riscv vfcvt_rtz_x_f(vfmul(vfcvt_f_x(X), 1/576))  truncation          riscv/...winograd_int8.h 1227-1235
  la    xvftintrz_w_s(xvfmul_s(xvffint_s_w(X)))    truncation          loongarch/...winograd_int8.h 4299-4304
  mips  __msa_ftint_s_w(__msa_fmul_w(ffint_s_w(X)))  MSACSR rounding mode (default nearest-even)  mips/... 3528-3537
  scalar tails: C integer division X / 576 (exact).
int->float conversion of X uses round-to-nearest-even in every ISA (default mode)."""
import numpy as np
T = 2**31 // 576
t = np.arange(-T, T + 1, dtype=np.int64)
X = (576 * t).astype(np.int32)
inv = np.float32(1.0 / 576)
p = X.astype(np.float32) * inv                     # numpy float32 multiply is RNE
trunc = np.trunc(p).astype(np.int64)
rne = np.rint(p).astype(np.int64)
for name, r in (("truncation (x86, arm, riscv, loongarch)", trunc), ("nearest-even (mips ftint_s_w, default MSACSR)", rne)):
    bad = r != t
    print(f"{name}: {int(bad.sum())} of {len(t)} wrong; |t| range of wrong ones: "
          f"{int(np.abs(t[bad]).min()) if bad.any() else '-'}..{int(np.abs(t[bad]).max()) if bad.any() else '-'}; "
          f"max |error| {int(np.abs(r - t).max())}")
w = np.nonzero(trunc != t)[0][:1]
if len(w): print(f"example (truncation): t = {int(t[w[0]])}, X = {int(X[w[0]])}, float product {float(p[w[0]])!r}, result {int(trunc[w[0]])}")
