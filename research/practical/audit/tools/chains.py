#!/usr/bin/env python3
"""Triage helper: find int16 accumulation chains in SIMD C source.
For each assignment  v = ADD16(v, ...)  count how many consecutive self-accumulations of v
occur before v is reset (assigned without itself as first arg) or consumed by a widening op.
Prints file:line of chain start, variable, chain length. Heuristic only (no CFG, loops are
reported with the loop body count; the caller must multiply by trip count by hand)."""
import re, sys
ADD16 = r'(?:_mm(?:256|512)?_(?:add|sub|adds|subs)_epi16|vaddq_s16|vsubq_s16|vmlal_s8|vmlal_high_s8|vmlaq_s16|__lasx_xvadd_h|__lasx_xvsub_h|__lsx_vadd_h|__lsx_vsub_h|wasm_i16x8_add|wasm_i16x8_sub|__riscv_vadd_vv_i16m\d|__riscv_vwmacc_vv_i16m\d|__riscv_vmacc_vv_i16m\d|__riscv_vwmacc_vx_i16m\d|vec_add|vec_sub)'
pat = re.compile(r'(\w+)\s*=\s*' + ADD16 + r'\s*\(\s*(\w+)\s*,')
for fn in sys.argv[1:]:
    lines = open(fn, errors='replace').read().split('\n')
    runs = {}
    for i, L in enumerate(lines, 1):
        for m in pat.finditer(L):
            v, a = m.group(1), m.group(2)
            if v == a:
                if v in runs and i - runs[v][1] <= 40:
                    runs[v] = (runs[v][0], i, runs[v][2] + 1)
                else:
                    if v in runs and runs[v][2] >= 4:
                        print(f"{fn}:{runs[v][0]}-{runs[v][1]} {v} x{runs[v][2]}")
                    runs[v] = (i, i, 1)
    for v, (s, e, c) in runs.items():
        if c >= 4: print(f"{fn}:{s}-{e} {v} x{c}")
