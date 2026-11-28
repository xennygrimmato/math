#!/usr/bin/env python3
"""Per-lane int16 bound for the bitnet.cpp TL1/TL2 LUT kernels (preset headers).
For every tbl_impl_* function: trip count of the k-loop x number of int16 additions of one
LUT value into the first accumulator per trip = LUT values summed per lane before widening.
TL1 LUT entry = +-b0 +-b1 (|b| <= 127), TL2 three-LUT entry = +-b0+-b1+-b2, two-LUT = +-b0+-b1.
Bound = count * max|entry|; SAFE iff <= 32767."""
import re, sys, glob
for fn in sorted(glob.glob(sys.argv[1] + '/preset_kernels/*/bitnet-lut-kernels-tl*.h')):
    src = open(fn).read(); tl2 = fn.endswith('tl2.h')
    defs = dict(re.findall(r'#define (BBK\w+) (\d+)', src))
    for m in re.finditer(r'inline \w+ (two_|three_)?tbl_impl_?(\w+)\((.*?)\n\}', src, re.S):
        two, name, body = m.group(1), m.group(2), m.group(3)
        two = (two == 'two_')
        kk = re.search(r'const int KK = (\w+) / (\d)', body)
        if not kk: continue
        bks = kk.group(1)
        defs2 = dict(re.findall(r'#define (BK2) (\d+)', src)); defs.update(defs2)
        bk = int(defs.get(bks, 0))
        KK = bk // int(kk.group(2))
        loop = re.search(r'for \(int k = 0; k < KK / (\d+); k\+\+\)', body)
        trips = KK // int(loop.group(1)) if loop else 1
        acc = 'vec_c0' if tl2 else r'vec_c\[0\]'
        adds = len(re.findall(acc + r' = _mm256_add_epi16\(' + acc + '|' + acc + r' \+=', body))
        n = trips * adds; emax = (254 if two else 381) if tl2 else 254
        print(f"{fn.split('/')[-2]:32s} {'TL2' if tl2 else 'TL1'} {('two_' if two else '')+name:16s} BK={bk:4d} values/lane={n:3d} bound={n*emax:6d} {'SAFE' if n*emax<=32767 else 'UNSAFE'} margin={32767-n*emax}")
