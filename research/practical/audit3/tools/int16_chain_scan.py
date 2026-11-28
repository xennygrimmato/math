#!/usr/bin/env python3
"""Count int8*int8 products accumulated in one int16 lane before it is widened, for ARM code
(NEON intrinsics, AArch64 inline asm, ARMv7 inline asm) and RVV intrinsics.

Usage: python3 -I int16_chain_scan.py FILE...   (reads the files as text, runs nothing)

Model (per file, sequential, one pass):
  intrinsics:  X = vmull_s8(a,b)            -> n[X] = 1
               X = vmlal_s8(Y,a,b)          -> n[X] = n[Y] + 1
               X = vaddq_s16(Y,Z)           -> n[X] = n[Y] + n[Z]
               vpadalq_s16(_, X) / vaddw_s16(_, ..X..) / vpaddlq_s16(X) / vmovl_s16(..X..)  -> consumed, record n[X]
  RVV:         X = __riscv_vwmul_vv_i16*    -> 1 ;  X = __riscv_vwmacc_vv_i16*(Y,..) -> n[Y]+1
               consumed by __riscv_vwadd*_i32 / __riscv_vwredsum* / __riscv_vwmacc*_i32
  AArch64 asm: smull/smull2 vN.8h -> 1;  smlal/smlal2 vN.8h -> +1;  sadalp/saddw(2) ... vN.8h|4h -> consumed
  ARMv7 asm:   vmull.s8 qN -> 1;  vmlal.s8 qN -> +1;  vpadal.s16 _, qN / vaddw.s16 _, _, dM -> consumed
Flags (for manual reading): an accumulate whose accumulator was never set in the scan (cross-iteration or
cross-block chain), or whose defining line is separated from it by a loop header or an asm label.
The scanner is a reading aid: every chain with n > 2, and every flag, was read by hand."""
import re, sys, collections

def scan(path):
    src = open(path, encoding='utf-8', errors='replace').read().split('\n')
    n = {}; dline = {}; hist = collections.Counter(); flags = []; maxsite = {}
    def setv(v, c, ln):
        n[v] = c; dline[v] = ln
    def consume(v, ln, kind):
        c = n.get(v)
        if c is None:
            flags.append((ln, f'{kind} consumes untracked {v}')); return
        hist[c] += 1
        if c > maxsite.get('max', (0, 0))[0]: maxsite['max'] = (c, ln)
        if c > 2: flags.append((ln, f'{kind} consumes {v} with {c} products'))
    def between_has_loop(a, b):
        return any(re.match(r'\s*(for|while)\s*\(', src[i]) or re.search(r'"\s*\d+:\s*\\n"', src[i]) for i in range(a, b - 1))
    for ln0, line in enumerate(src):
        ln = ln0 + 1
        s = line.split('//')[0]
        # ---------- intrinsics
        for m in re.finditer(r'(?:int16x8_t\s+|int16x4_t\s+)?(\w+)\s*=\s*vmull_s8\s*\(', s):
            setv(m.group(1), 1, ln)
        for m in re.finditer(r'(\w+)\s*=\s*vmlal_s8\s*\(\s*(\w+)\s*,', s):
            x, y = m.groups()
            if y not in n: flags.append((ln, f'vmlal_s8 into untracked {y}')); c = 1
            else:
                c = n[y] + 1
                if between_has_loop(dline[y], ln): flags.append((ln, f'vmlal_s8 acc {y} defined at {dline[y]} before a loop'))
            setv(x, c, ln)
        for m in re.finditer(r'(\w+)\s*=\s*vaddq_s16\s*\(\s*(\w+)\s*,\s*(\w+)\s*\)', s):
            x, y, z = m.groups()
            if y in n and z in n: setv(x, n[y] + n[z], ln)
        for m in re.finditer(r'vpadalq_s16\s*\(\s*\w+\s*,\s*(\w+)\s*\)', s): consume(m.group(1), ln, 'vpadalq_s16')
        for m in re.finditer(r'vpaddlq_s16\s*\(\s*(\w+)\s*\)', s): consume(m.group(1), ln, 'vpaddlq_s16')
        for m in re.finditer(r'vaddw_s16\s*\(\s*\w+\s*,\s*vget_(?:low|high)_s16\s*\(\s*(\w+)\s*\)\s*\)', s): consume(m.group(1), ln, 'vaddw_s16')
        for m in re.finditer(r'vaddw_high_s16\s*\(\s*\w+\s*,\s*(\w+)\s*\)', s): consume(m.group(1), ln, 'vaddw_high_s16')
        for m in re.finditer(r'vmovl_s16\s*\(\s*vget_(?:low|high)_s16\s*\(\s*(\w+)\s*\)\s*\)', s): consume(m.group(1), ln, 'vmovl_s16')
        for m in re.finditer(r'vmovl_high_s16\s*\(\s*(\w+)\s*\)', s): consume(m.group(1), ln, 'vmovl_high_s16')
        # ---------- RVV
        for m in re.finditer(r'(\w+)\s*=\s*__riscv_vwmul_vv_i16\w*\s*\(', s): setv(m.group(1), 1, ln)
        for m in re.finditer(r'(\w+)\s*=\s*__riscv_vwmacc_v[vx]_i16\w*\s*\(\s*(\w+)\s*,', s):
            x, y = m.groups(); c = n.get(y, 0) + 1
            if y not in n: flags.append((ln, f'vwmacc i16 into untracked {y}'))
            setv(x, c, ln)
        for m in re.finditer(r'__riscv_vw(?:add|redsum|macc)\w*_i32\w*\s*\(([^;]*)', s):
            for v in re.findall(r'\b(\w+)\b', m.group(1)):
                if v in n: consume(v, ln, 'rvv widen')
        # ---------- AArch64 asm
        for m in re.finditer(r'"\s*smull2?\s+v(\d+)\.8h', s): setv('v' + m.group(1), 1, ln)
        for m in re.finditer(r'"\s*smlal2?\s+v(\d+)\.8h', s):
            v = 'v' + m.group(1)
            if v not in n: flags.append((ln, f'smlal into unset {v}')); c = 1
            else:
                c = n[v] + 1
                if between_has_loop(dline[v], ln): flags.append((ln, f'smlal {v} defined at {dline[v]} before a label'))
            setv(v, c, ln)
        for m in re.finditer(r'"\s*sadalp\s+v\d+\.4s,\s*v(\d+)\.8h', s): consume('v' + m.group(1), ln, 'sadalp')
        for m in re.finditer(r'"\s*saddw2?\s+v\d+\.4s,\s*v\d+\.4s,\s*v(\d+)\.[48]h', s): consume('v' + m.group(1), ln, 'saddw')
        for m in re.finditer(r'"\s*saddlp\s+v\d+\.4s,\s*v(\d+)\.8h', s): consume('v' + m.group(1), ln, 'saddlp')
        # ---------- ARMv7 asm
        for m in re.finditer(r'"\s*vmull\.s8\s+q(\d+)', s): setv('q' + m.group(1), 1, ln)
        for m in re.finditer(r'"\s*vmlal\.s8\s+q(\d+)', s):
            v = 'q' + m.group(1)
            if v not in n: flags.append((ln, f'vmlal.s8 into unset {v}')); c = 1
            else:
                c = n[v] + 1
                if between_has_loop(dline[v], ln): flags.append((ln, f'vmlal.s8 {v} defined at {dline[v]} before a label'))
            setv(v, c, ln)
        for m in re.finditer(r'"\s*vpadal\.s16\s+q\d+,\s*q(\d+)', s): consume('q' + m.group(1), ln, 'vpadal.s16')
        for m in re.finditer(r'"\s*vaddw\.s16\s+q\d+,\s*q\d+,\s*d(\d+)', s): consume('q' + str(int(m.group(1)) // 2), ln, 'vaddw.s16')
    return hist, flags, maxsite.get('max')

if __name__ == '__main__':
    for p in sys.argv[1:]:
        h, f, mx = scan(p)
        print(f'{p}: chains by products/lane {dict(sorted(h.items()))}; max {mx}; flags {len(f)}')
        for ln, msg in f: print(f'    line {ln}: {msg}')

# ---------------------------------------------------------------------------------------------
# LoongArch LSX/LASX and MIPS MSA: products into 16-bit lanes.
#   X = vmulwev_h_b(..)            -> 1     X = vmaddwod_h_b(Y,..) / vmaddwev_h_b(Y,..) -> n[Y]+1
#   X = vmul_h / xvmul_h / mulv_h  -> 1 (operands are sign-extended int8 at every site; checked by hand)
#   dotp_s_h(..)                   -> 2     X = dpadd_s_h(Y,..) -> n[Y]+2
#   X = vadd_h / addv_h (Y,Z)      -> n[Y]+n[Z]   (only if both are product chains)
# Reported: the histogram of chain lengths at each (re)definition, and every chain > 2.
def scan_la_mips(path):
    src = open(path, encoding='utf-8', errors='replace').read().split('\n')
    n = {}; hist = collections.Counter(); flags = []
    for ln0, line in enumerate(src):
        ln = ln0 + 1; s = line.split('//')[0]
        for m in re.finditer(r'(\w+)\s*=\s*(?:\(\w+\)\s*)?__(?:lsx_v|lasx_xv)mulwev_h_b\s*\(', s): n[m.group(1)] = 1; hist[1] += 1
        for m in re.finditer(r'(\w+)\s*=\s*(?:\(\w+\)\s*)?__(?:lsx_v|lasx_xv)maddw(?:ev|od)_h_b\s*\(\s*(\w+)', s):
            x, y = m.groups(); c = n.get(y, 0) + 1
            if y not in n: flags.append((ln, f'maddw_h_b into untracked {y}'))
            n[x] = c; hist[c] += 1
            if c > 2: flags.append((ln, f'{x}: {c} products in int16'))
        for m in re.finditer(r'(\w+)\s*=\s*(?:\(\w+\)\s*)?__(?:lsx_vmul_h|lasx_xvmul_h|msa_mulv_h)\s*\(', s): n[m.group(1)] = 1; hist[1] += 1
        for m in re.finditer(r'__msa_dotp_s_h\s*\(', s): hist[2] += 1
        for m in re.finditer(r'(\w+)\s*=\s*(?:\(\w+\)\s*)?__msa_dpadd_s_h\s*\(\s*(\w+)', s):
            flags.append((ln, f'dpadd_s_h accumulates int8 dots in int16 ({m.group(2)})'))
        for m in re.finditer(r'(\w+)\s*=\s*(?:\(\w+\)\s*)?__(?:lsx_vadd_h|lasx_xvadd_h|msa_addv_h)\s*\(\s*(?:\(\w+\)\s*)?(\w+)\s*,\s*(?:\(\w+\)\s*)?(\w+)', s):
            x, y, z = m.groups()
            if y in n and z in n:
                c = n[y] + n[z]; n[x] = c; hist[c] += 1
                if c > 2: flags.append((ln, f'{x}: {c} products in int16 via add_h'))
    return hist, flags

if __name__ == '__main__':
    for p in sys.argv[1:]:
        if 'loongarch/' in p or 'mips/' in p:
            h, f = scan_la_mips(p)
            print(f'{p} [la/mips rules]: chains {dict(sorted(h.items()))}; flags {len(f)}')
            for ln, msg in f: print(f'    line {ln}: {msg}')
