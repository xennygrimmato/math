#!/usr/bin/env python3
"""Element-level replicas of two llama.cpp RVV kernels (commit 115deee8, ggml/src/ggml-cpu/arch/riscv/quants.c)
against the scalar reference ggml_vec_dot_*_generic (ggml/src/ggml-cpu/quants.c), written from the RVV 1.0
spec and the RVV C intrinsic spec semantics (not compiled, not run on hardware):

  A. ggml_vec_dot_iq3_xxs_q8_K_vl1024 (lines 5374-5455; dispatcher sends VLEN >= 1024 here, line 5469)
     reduction loop  v_accum = vslidedown(v_accum, 32, vl=32)  (line 5447)
  B. ggml_vec_dot_iq2_s_q8_K_vl1024   (lines 4057-4211; dispatcher 'default' = any VLEN not 128/256/512)
     scale nibble selection  v_nib = vmerge_vvm(v_lo_g, v_hi_g, m_even)  (line 4189)
  C. ggml_vec_dot_iq2_xxs_q8_K_vl512  (lines 4708-4779; VLEN >= 512) dot_all = vslidedown(dot_all, j*32, 32)

Semantics used: vmerge.vvm vd[i] = v0[i] ? vs1[i] : vs2[i], intrinsic argument order (vs2, vs1, v0, vl);
vslidedown.vx vd[i] = vs2[i+off] (0 if i+off >= VLMAX) for i < vl; elements i >= vl are tail, which under
the default (ta) policy are agnostic: they either keep the destination's previous value or become all ones.
Tail model 'undisturbed-inplace' = destination register is the source register and the tail keeps its
value (what most hardware does when the compiler allocates in place); 'ones' = tail all ones (-1 in i16).
The lookup tables are parsed at run time from the upstream ggml-common.h given on the command line
(not stored here)."""
import re, sys, random

def parse_table(src, name, bits):
    m = re.search(name + r'\s*,\s*' + r'(\d+)\)', src)  # GGML_TABLE_BEGIN(type, name, N)
    start = src.index(name)
    body = src[src.index('\n', start):src.index('GGML_TABLE_END', start)]
    vals = [int(v, 16) if v.lower().startswith('0x') else int(v) for v in re.findall(r'0x[0-9a-fA-F]+|-?\d+', body)]
    return vals

hdr = open(sys.argv[1]).read()
IQ2S = parse_table(hdr, 'iq2s_grid', 64); assert len(IQ2S) == 1024
IQ3XXS = parse_table(hdr, 'iq3xxs_grid', 32); assert len(IQ3XXS) == 256
def ksign(k): return k | ((bin(k).count('1') & 1) << 7)
KEVEN = [[-1 if (ksign(k) >> j) & 1 else 1 for j in range(8)] for k in range(128)]
def b8(v, j): return (v >> (8*j)) & 0xff
def s8(x): x &= 0xff; return x - 256 if x > 127 else x
def s16(x): x &= 0xffff; return x - 65536 if x > 32767 else x

# ---------------- A. IQ3_XXS ----------------
def iq3xxs_ref(qs, q8):
    gas = qs[64:96]; bsum = 0
    for ib in range(8):
        aux = int.from_bytes(bytes(gas[4*ib:4*ib+4]), 'little'); ls = 2*(aux >> 28) + 1; sumi = 0
        for l in range(4):
            g1 = IQ3XXS[qs[8*ib+2*l]]; g2 = IQ3XXS[qs[8*ib+2*l+1]]; sg = KEVEN[(aux >> 7*l) & 127]
            for j in range(4):
                sumi += b8(g1, j) * q8[32*ib+8*l+j] * sg[j]
                sumi += b8(g2, j) * q8[32*ib+8*l+4+j] * sg[4+j]
        bsum += sumi * ls
    return bsum

def iq3xxs_vl1024(qs, q8, tail):
    VLMAX = 4*1024//16                      # i16m4 at VLEN 1024
    mags = []
    for k in range(64): mags += [b8(IQ3XXS[qs[k]], j) for j in range(4)]       # vluxei16 u32m2, reinterpret u8m2
    aux = [int.from_bytes(bytes(qs[64+4*i:68+4*i]), 'little') for i in range(8)]
    signs = []
    for g in range(32): signs += KEVEN[(aux[g >> 2] >> (7*(g & 3))) & 127]       # v_gather_idx = id>>2, shift (id&3)*7
    fin = [s8(m*s) for m, s in zip(mags, signs)]                                 # vmul i8 (|m|<=62, fits)
    dot = [s16(q*f) for q, f in zip(q8, fin)] + [0]*(VLMAX-256)                 # vwmul i16m4, vl=256
    acc = dot[:]; total = 0
    if tail == 'fixed':                       # separate slide per j from the unmodified v_dot
        return sum(sum(dot[32*j:32*j+32]) * (2*(aux[j] >> 28) + 1) for j in range(8))
    for j in range(8):
        scale = 2*(aux[j] >> 28) + 1
        total += sum(acc[:32]) * scale                                           # vwredsum vl=32
        new = [acc[i+32] if i+32 < VLMAX else 0 for i in range(32)]              # vslidedown off 32, vl 32
        tailv = acc[32:] if tail == 'undisturbed-inplace' else [-1]*(VLMAX-32)
        acc = new + tailv
    return total

# ---------------- B. IQ2_S ----------------
def iq2s_ref(qs, qh, scales, q8):
    signs = qs[32:64]; bsum = 0
    for ib in range(8):
        ls1 = 1 + 2*(scales[ib] & 0xf); ls2 = 1 + 2*(scales[ib] >> 4); s1 = s2 = 0
        for l in range(4):
            g = IQ2S[qs[4*ib+l] | ((qh[ib] << (8-2*l)) & 0x300)]
            v = sum(q8[32*ib+8*l+j] * b8(g, j) * (-1 if signs[4*ib+l] & (1 << j) else 1) for j in range(8))
            if l < 2: s1 += v
            else: s2 += v
        bsum += ls1*s1 + ls2*s2
    return bsum                                   # kernel and reference both later multiply by 0.125*d

def iq2s_vl1024(qs, qh, scales, q8, merge='as_written'):
    gq = [i >> 2 for i in range(32)]; sh = [11, 9, 7, 5]*8
    off = [((qs[k] << 3) | ((qh[gq[k]] << sh[k]) & 0x1800)) for k in range(32)]
    grid = []
    for o in off: grid += [b8(IQ2S[o >> 3], j) for j in range(8)]
    sgn = qs[32:64]
    neg = [(sgn[i >> 3] & (1 << (i & 7))) != 0 for i in range(256)]
    q8s = [s8(-q) if n else q for q, n in zip(q8, neg)]                          # vrsub_mu
    dot = [s16(s8(g)*q) for g, q in zip(grid, q8s)]
    sums = [sum(dot[16*k:16*k+16]) for k in range(16)]                          # masked vwredsum + slides (exact)
    lo = [s & 0xf for s in scales]; hi = [s >> 4 for s in scales]
    nib = []
    for k in range(16):
        m_even = (k & 1) == 0
        if merge == 'as_written': nib.append(hi[k >> 1] if m_even else lo[k >> 1])   # vmerge(lo, hi, m_even)
        else: nib.append(lo[k >> 1] if m_even else hi[k >> 1])                        # fixed
    return sum(s * (2*n + 1) for s, n in zip(sums, nib))

# ---------------- C. IQ2_XXS vl512 loop only ----------------
def slide_loop_xxs(blocks, tail):
    VLMAX = 8*512//16
    acc = [v for b in blocks for v in b]; out = []
    for j in range(8):
        new = [acc[i + 32*j] if i + 32*j < VLMAX else 0 for i in range(32)]
        acc = new + (acc[32:] if tail == 'undisturbed-inplace' else [-1]*(VLMAX-32))
        out.append(sum(acc[:32]))
    return out

if __name__ == '__main__':
    rnd = random.Random(1)
    print("A. IQ3_XXS vl1024 vs generic, random blocks (q8 in [-127,127]); integer block sums")
    bad = 0
    for t in range(200):
        qs = [rnd.randrange(256) for _ in range(96)]; q8 = [rnd.randint(-127, 127) for _ in range(256)]
        r = iq3xxs_ref(qs, q8); assert iq3xxs_vl1024(qs, q8, 'fixed') == r
        bad += iq3xxs_vl1024(qs, q8, 'undisturbed-inplace') != r
        if t >= 3: continue
        print(f"  block {t}: ref {r:8d}  kernel(undisturbed) {iq3xxs_vl1024(qs, q8, 'undisturbed-inplace'):8d}  kernel(ones) {iq3xxs_vl1024(qs, q8, 'ones'):8d}")
    print(f"  {bad}/200 random blocks differ (undisturbed tail); front end with a non-cumulative slide agrees on all 200")
    # minimal witness: q8 = +1 on sub-block 2 only, all grid index 0, scales nibble 0, sign index 0
    qs = [0]*64 + [0]*32; q8 = [0]*64 + [1]*32 + [0]*160
    print(f"  witness (q8=1 on elements 64..95 only, all-zero IQ3_XXS block): ref {iq3xxs_ref(qs, q8)}, kernel {iq3xxs_vl1024(qs, q8, 'undisturbed-inplace')} (undisturbed), {iq3xxs_vl1024(qs, q8, 'ones')} (ones)")
    print("B. IQ2_S vl1024 vs generic")
    bad = 0
    for t in range(200):
        qs = [rnd.randrange(256) for _ in range(64)]; qh = [rnd.randrange(256) for _ in range(8)]
        sc = [rnd.randrange(256) for _ in range(8)]; q8 = [rnd.randint(-127, 127) for _ in range(256)]
        r = iq2s_ref(qs, qh, sc, q8); k = iq2s_vl1024(qs, qh, sc, q8); f = iq2s_vl1024(qs, qh, sc, q8, 'fixed')
        assert f == r
        bad += (k != r)
        if t < 3: print(f"  block {t}: ref {r:9d}  kernel {k:9d}  fixed {f:9d}")
    print(f"  {bad}/200 random blocks differ; with the merge operands swapped all 200 agree")
    qs = [0]*64; qh = [0]*8; sc = [0xF0] + [0]*7; q8 = [1]*16 + [0]*240
    print(f"  witness (scales[0]=0xF0, q8=1 on elements 0..15): ref {iq2s_ref(qs, qh, sc, q8)}, kernel {iq2s_vl1024(qs, qh, sc, q8)}")
    print("C. IQ2_XXS vl512 slide loop, blocks b_j = all (j+1):")
    blocks = [[j+1]*32 for j in range(8)]
    print("  want            ", [32*(j+1) for j in range(8)])
    print("  undisturbed-inpl", slide_loop_xxs(blocks, 'undisturbed-inplace'))
    print("  tail all ones   ", slide_loop_xxs(blocks, 'ones'))

# ---------------- D. Q3_K/Q6_K vl512 accumulator pattern (lines 1462-1470, 2593-2601) ----------------
def q6k_vl512_acc(prods, scales, policy):
    """prods[j] = 32 int16 products of one 32-element group in iteration j (2 iterations x 4 groups modelled
    as a list of (va, s_lo, s_hi)); vaux = vwmacc(vaux, s_lo, va, vl=16)  [ta];
    vaux = vwmacc_m(mask = idx>15, vaux, s_hi, va, vl=32)  [ta, ma]."""
    vaux = [0]*32
    for va, s_lo, s_hi in prods:
        new = [vaux[i] + s_lo*va[i] for i in range(16)]
        vaux = new + (vaux[16:] if policy == 'undisturbed' else [-1]*16)
        vaux = [(vaux[i] if policy == 'undisturbed' else -1) if i < 16 else vaux[i] + s_hi*va[i] for i in range(32)]
    return sum(vaux)
if __name__ == '__main__':
    rnd = random.Random(3)
    groups = [([rnd.randint(-4064, 4064) for _ in range(32)], rnd.randint(-32, 31), rnd.randint(-32, 31)) for _ in range(2)]
    exact = sum(sum(s_lo*v for v in va[:16]) + sum(s_hi*v for v in va[16:]) for va, s_lo, s_hi in groups)
    print("D. Q6_K/Q3_K vl512 accumulator (one vaux register, two loop iterations):")
    print(f"  exact {exact}, undisturbed {q6k_vl512_acc(groups, None, 'undisturbed')}, agnostic=all-ones {q6k_vl512_acc(groups, None, 'ones')}")
