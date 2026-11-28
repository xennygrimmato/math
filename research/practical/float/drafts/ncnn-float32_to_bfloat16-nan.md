# DRAFT (not filed) — ncnn `float32_to_bfloat16` turns some NaNs into ±inf or ±0

**Target:** Tencent/ncnn at `e8a008917ed6e477b14abf48ccb3a95fe6a778f6`, `src/mat.h:826-836`:

```c
return (tmp.u + 0x8000) >> 16;
```

Rounding ties away from zero is intentional (PR 6925). But the expression has no NaN case, so a NaN whose payload lies
only in the low 16 bits truncates to infinity, and a NaN whose upper payload is all ones carries into the sign bit
(or wraps the 32-bit word):

| input (NaN) | output | meaning |
|---|---|---|
| 0x7f807fff | 0x7f80 | +inf |
| 0x7fff8000 | 0x8000 | −0 |
| 0xffff8000 | 0x0000 | +0 |

Exhaustive over all 2^32 inputs (our model of the expression): 131,070 of the 16,777,214 NaN patterns stop being NaN
(65,534 become ±inf, 65,536 become ±0); all other inputs behave as round-half-away. The common NaNs (0x7fc00000,
0xffc00000) are fine, so this matters only for NaN payloads produced by arithmetic on unusual inputs or by
reinterpretation. XNNPACK's `math_cvt_bf16_fp32` (4c8a38ea, `src/xnnpack/math.h:467-483`) handles this case by setting
the quiet bit; that pattern (`if ((u & 0x7fffffff) > 0x7f800000) return (u >> 16) | 0x40;`) would fix it.

Separately, for the record (by design, not part of the report): `float32_to_float16` (`src/mat.cpp:1928-1981`)
rounds ties away (30,720 inputs differ from RNE) and flushes every result in the fp16 subnormal range to ±0
(184,549,374 inputs), as the maintainer explained in issue 4962.

**Searched:** ncnn issues/PRs for "bfloat16 nan", "float16 subnormal", "fp16 round even", "float32_to_float16
rounding": found 4962 (subnormal flush, by design) and 6925 (ties-away rounding, by design); nothing on NaN.
