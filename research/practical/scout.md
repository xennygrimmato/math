# Practical targets for exact search + checked proofs: scouting report

Date: 2026-11-28. Machine: 4 vCPU Intel Xeon (Sapphire Rapids class, 2.1 GHz; AVX2, AVX-512
F/BW/VL/VBMI/VNNI/VPOPCNTDQ/GFNI, AMX), 15 GB RAM, no GPU, shared VM (timings vary by about ±20 %
between runs; minima over repetitions are reported).

Status of everything below: **scouting**. Every UNSAT is a solver verdict without a checked
proof; every found circuit was re-verified by direct evaluation on all inputs; every kernel was
compared bit-for-bit with a scalar reference before timing. Nothing here is a finished result.

## 0. Summary

| rank | target | odds of a real, novel, measurable gain | odds of a citable artefact | kill tests run |
|---|---|---|---|---|
| 1 | Certified arithmetic for integer inference kernels (overflow, saturation, rounding; safe fold intervals) | ~35 % (a new upstream-confirmed defect or a provably safe speed-up within two weeks) | ~65 % | 3 (all passed, but both concrete defects we re-found are already reported) |
| 2 | Exact AND-count / AND-depth tables for the arithmetic blocks of MPC inference | ≤ 10 % for practitioners (largest saving measured: 1 AND gate) | ~60 % (a small exact table with checked proofs) | 1 batch of 57 SAT runs |
| 3 | Ternary / low-bit CPU kernels | ~10 % (no role for exact search; engineering niche only) | ~30 % (cross-CPU benchmark note) | 2 (both negative for our angle) |
| 4 | Addition-minimal, small-coefficient fast matrix multiplication schemes for accelerators | ~10 % | ~30 % | none run |
| 5 | Selection (top-k) comparator networks for small n | ~5 % | ~25 % | none run |
| — | Einsum / tensor-network contraction order | dropped | | |

Recommendation: take target 1. It is the only one where the kill tests show (a) real defects
of this kind exist in shipped LLM inference code, (b) our tools decide the questions in
seconds, and (c) there is a clear route to something practitioners use (upstream fixes, a
compatibility table). The price is that it is verification engineering, not a new theorem, and
that other people are already finding the same bugs by hand.

## 1. Certified arithmetic for integer inference kernels  (rank 1)

### Problem

For each integer SIMD kernel of a quantised-inference library, state the exact function it
should compute (an integer dot product, or a rounding rule) and the input domain the library
promises, and then either prove that the kernel equals the specification on that domain or
produce an input where it does not. Report also the largest domain / the longest accumulation
interval for which the proof still goes through (that number is a free speed-up when the code
folds more often than needed, and a bug when it folds less often).

Kernels in scope: the dot kernels of ggml / llama.cpp (`quants.c`, x86 and NEON, formats Q4_0,
Q8_0, Q4_K…Q6_K, TQ1_0, TQ2_0), bitnet.cpp (I2_S multiply-add, TL1/TL2 tables, the I2_S path in
the GEMM dispatcher), XNNPACK qs8/qd8 GEMM microkernels, the ONNX Runtime quantised GEMM for
u8×s8, and the requantisation routines of TFLite/LiteRT, TFLite Micro, CMSIS-NN, TOSA `RESCALE`,
TVM QNN.

### Who would use it

Maintainers of llama.cpp/ggml and bitnet.cpp (bug reports with minimal inputs and a proved fix);
converter authors who need bit-exact agreement between runtimes (TOSA converter, TFLite Micro,
ExecuTorch quantised back ends); FPGA/ASIC teams who re-implement these kernels in RTL and need
the exact reference semantics.

### State of the art (sources opened today)

* bitnet.cpp, ARM: garbage text on ARMv8.0 cores without the dot-product extension; root cause
  suspected to be an int16 accumulator that receives 256 products before widening. Issue open
  since February 2026. https://github.com/microsoft/BitNet/issues/411 ; also listed in an audit,
  https://github.com/microsoft/BitNet/issues/525 and https://github.com/microsoft/BitNet/issues/468
* bitnet.cpp, x86 AVX2: "latent int16 overflow in `ggml_vec_dot_i2_i8_s_1x1`", open since
  September 2026, found by a hand bound derivation: https://github.com/microsoft/BitNet/issues/629 .
  The same reporter measured a 7.5 % speed-up from folding the int16 accumulator every 10 blocks
  instead of every block in the GEMM path: issue 628 (read through a mirror,
  https://baike.dev/en/tools/microsoft-bitnet/issues/628 ; the GitHub page itself was not opened).
* TFLite requantisation: double rounding (gemmlowp) versus single rounding give different
  results; https://github.com/tensorflow/tensorflow/issues/25087 (2019–2023). LiteRT still mixes
  the two inside one model (XNNPACK delegate single-rounds, built-in kernels double-round), which
  breaks bit-exact conversion; open May–November 2026:
  https://github.com/google-ai-edge/LiteRT/issues/7441 . Reference code:
  https://github.com/tensorflow/tflite-micro/blob/0a7eaa3c/tensorflow/lite/kernels/internal/common.cc
* Source files read directly today (raw GitHub): `src/ggml-bitnet-mad.cpp` of bitnet.cpp (sha256
  1fc593af…603d4863) and `ggml/src/ggml-cpu/arch/x86/quants.c` of llama.cpp.
* Not opened, from memory only: synthesis-based instruction selection for fixed-point vector code
  (Rake, Pitchfork, in the Halide ecosystem) and translation validation for LLVM (Alive2). These
  verify compiler rewrites, not the hand-written kernels above. A proper search for existing
  "verified SIMD inference kernel" work is the first item of the plan.

### What our tools add

Issue reports so far are hand derivations plus a test. We can give machine-checked statements:
bit-vector SMT / SAT with proof logs (and Lean 4 `BitVec` for the small lemmas) for the per-step
invariants, exhaustive enumeration where the domain is small, and differential testing against
the compiled kernels (AVX2 and AVX-512 run natively here).

### Kill tests run now

**K1. Requantisation, bit-precise SMT** (`requant/requant_z3.py`, log `results/requant.log`).
Model: gemmlowp double rounding = `RoundingDivideByPOT(SaturatingRoundingDoublingHighMul(x, M), -s)`
and single rounding = `(x*M + 2^(30-s)) >> (31-s)`, for all 32-bit x, all multipliers
2^30 ≤ M < 2^31, all right shifts 0…31 (left shifts and the one saturating input are outside the
model). Python integer arithmetic is the independent reference.

* The example of issue 25087 is reproduced: double = 12, single = 11, exact value 11.4991.
* A witness that the two differ: found in 0.3 s.
* `|double − single| ≥ 2` is **unsatisfiable over the whole domain: 2.6 s** (solver verdict).
* On 400 000 random inputs (|x| ≤ 2^20, shifts 1…12) the two differ in 4.21 % of cases; single
  rounding equalled round-to-nearest of the exact rational in all of them, double rounding was
  the one that was off (always by exactly 1).

So the questions converter authors argue about in these threads are decided in seconds.

**K2. Accumulation bound of a shipped kernel** (`requant/i16_accum_replica.c`, log
`results/i16_accum_replica.log`). Reading the AVX2 path of bitnet.cpp's I2_S kernel: 32 iterations
each add four `VPMADDUBSW` results into one int16 accumulator before widening, so one int16 lane
holds 256 products `code·y` with code ∈ {0,1,2}, y int8: worst case 256·2·127 = 65024 > 32767.
We did not execute the upstream code (building downloaded code was not permitted in this
session); we wrote our own replica of the schedule and compared it with exact arithmetic:

| input (4096 elements) | exact | replica, fold every 32 | replica, fold every 8 |
|---|---|---|---|
| random weights, y uniform in [−127,127] | 12506 | 12506 | 12506 |
| random weights, y = 127 everywhere | 532003 | −254429 (wrong) | 532003 |
| random weights, y uniform in [112,127] | 500204 | 303596 (wrong) | 500204 |
| random weights, y uniform in [96,127] | 466841 | 466841 | 466841 |
| all weights +1, y = 63 | 516096 | 516096 | 516096 |
| all weights +1, y = 64 | 524288 | −524288 (wrong) | 524288 |

The threshold is exactly where the bound predicts (256·2·64 = 32768). With random weights and a
constant activation c the replica was wrong in 0 / 14 / 1118 / 2000 of 2000 trials for
c = 100 / 109 / 118 / 127. **This defect is already reported** (issue 629, with measurements on
the real model weights; the reporter rates it low severity because the default build dispatches
to a different path). Our test therefore shows only that the method finds such things in under an
hour, and that the replica agrees with the published analysis.

**K3. A negative audit.** llama.cpp `ggml_vec_dot_tq2_0_q8_K` (AVX2), read by hand: per 256-element
block, two iterations put 16 products `code·y` (code ≤ 3 after masking, |y| ≤ 128) in each int16
lane, then subtract a block sum of at most 16·128: bound 16·3·128 + 2048 = 8192 < 32767. Safe with
a wide margin (the source comment "256*127 still fits" is conservative). Not machine-checked.

Simple consequence of the same arithmetic, for the bitnet layout (4 `VPMADDUBSW` results per
128-weight block): the longest safe fold interval is 16 blocks for codes in {0,1,2} (the negative
extreme 16·4·2·2·(−128) = −32768 fits exactly) and 10 blocks if code 3 is allowed. Issue 628
reports the same two numbers.

### Honest odds

* A new defect or provably safe speed-up, confirmed upstream, within two weeks: about 35 %. The
  two libraries we looked at are being audited by others right now; the unexplored ground is the
  remaining ggml formats on NEON/AVX-512/RVV/LoongArch paths, XNNPACK, and requantisation variants.
* A citable artefact (specifications, proofs, a compatibility table of rounding modes with exact
  difference sets): about 65 %.
* Risk: it is engineering. If no new defect turns up, the result is "these N kernels are proved
  exact on these domains", which is useful but modest.

### One-week plan

1. Day 1: prior-work search for verified SIMD/quantised kernels (Halide/Rake/Pitchfork, Alive2,
   CompCert-style, any Lean/Coq/Isabelle model of AVX2/NEON integer intrinsics). Decide whether to
   reuse an existing intrinsic semantics. Read all open arithmetic issues of bitnet.cpp, llama.cpp,
   XNNPACK, LiteRT so that nothing known is re-reported.
2. Day 1–2: a small bit-vector semantics for about 25 intrinsics (x86: `maddubs`, `madd`, `dpbusd(s)`,
   `add/sub/abs/sign`, shifts, `and`, `permutex2var`, `cvtepi`; NEON: `vmlal`, `vpadal`, `vdot`,
   `sqrdmulh`, `rshl`), each validated exhaustively per lane against the hardware instruction on
   this machine (x86) and against the Arm pseudo-code (NEON; hardware check needs an Arm host or an
   emulator, which we do not have here).
3. Day 2–4: inventory of every integer dot kernel in ggml `quants.c` (x86 + NEON) and bitnet.cpp:
   input domain promised by the quantiser, accumulation schedule, derived bound, verdict (safe
   with margin / safe only because the quantiser never emits the extreme value / unsafe). Each
   "unsafe" gets a minimal input and a test against the real compiled function (permission to
   build upstream code is needed for that step).
4. Day 3–5: requantisation matrix: gemmlowp double rounding, TFLite single rounding, the 16-bit
   multiplier variant for int64 accumulators, CMSIS-NN, TOSA single/double, XNNPACK's float-based
   and fixed-point variants. For each pair: SMT proof of the exact set where they differ and the
   maximal difference; Lean 4 statements for the two or three lemmas worth keeping.
5. Day 5–7: file issues / patches upstream for anything new; write the table; write up limits.

Stop rule: if by day 4 the inventory shows no kernel in the "unsafe" or "safe only by an
unchecked invariant" class beyond the reported ones, reduce the project to the requantisation
matrix and publish that alone.

## 2. Exact AND-count tables for MPC arithmetic blocks  (rank 2)

### Problem

Multiplicative complexity (number of AND gates when XOR is free) and AND-depth of the small
blocks from which Boolean-circuit MPC builds non-linear layers: comparison, max/min, ReLU on
additive shares, sign bit of a sum, saturating addition, argmax, small multipliers.

### Who would use it

Garbled-circuit and GMW back ends (EMP-toolkit, MP-SPDZ binary circuits, ABY/MOTION, Bristol-format
circuit libraries). Not TFHE-rs/Concrete (cost there is programmable bootstraps on small-integer
blocks) and not CKKS-based inference (polynomial approximations). Current private-transformer
systems mostly use OT/FSS comparison protocols or HE rather than generic AND-gate circuits, so
the audience is shrinking. Surveys opened: https://arxiv.org/abs/2505.10315 ,
https://arxiv.org/html/2509.25072 , https://eprint.iacr.org/2025/1534.pdf .

### State of the art (opened)

* Standard blocks: comparison ℓ non-XOR gates, multiplexer ℓ, min/max block = comparison +
  multiplexer = 2ℓ: Kolesnikov–Sadeghi–Schneider 2009, https://encrypto.de/papers/KSS09SPEEDCC.pdf
* Exact MC of all Boolean functions on ≤ 6 inputs, MC of Hamming weight (n − H(n)), symmetric
  functions: NIST circuit complexity project, https://csrc.nist.gov/projects/circuit-complexity ,
  https://csrc.nist.gov/projects/circuit-complexity/list-of-circuits
* 2026 activity on exactly our kind of statement, with Lean 4: MC of four-term binary polynomial
  multiplication is 9 (https://arxiv.org/abs/2608.30238); MC of the three-bit low-half integer
  multiplier is 6, first found by SAT with a 651-cube LRAT certificate
  (https://arxiv.org/abs/2611.15992); MC of the 2×2-bit integer multiplier is 4
  (https://slopdealer.com/research/papers/mf-150/, a web note, not peer reviewed).

### Kill test run now

`mc/mcsat.py` (truth-table SAT encoding, same circuit model as `tools/mc222`, CaDiCaL through
PySAT, 300 s limit per instance (900 s in the first batch), three in parallel). Logs: `results/mc_calib.log`,
`results/mc_summary.txt`.

| function | inputs | textbook ANDs | result | note |
|---|---|---|---|---|
| Hamming weight, n = 4, 5, 6, 7 | n | n − H(n) = 3, 3, 4, 4 | 3, 3, 4, 4 (k−1 UNSAT) | calibration, matches the known formula |
| 2×2-bit multiplier | 4 | 4 | 4 (3 UNSAT) | calibration, known |
| 3-bit low-half multiplier | 6 | 6 | 6-gate circuit found in 126 s | lower bound not attempted (known, 651 cubes) |
| a < b, 2 and 3 bits | 4, 6 | n | 2, 3 (k−1 UNSAT) | tight by the degree bound, known |
| max(a,b), 2 bits | 4 | 4 | **3** (2 UNSAT) | one gate below comparison + multiplexer |
| max(a,b), 3 bits | 6 | 6 | **5** (4 UNSAT in 109 s) | one gate below; (min,max) pair also 5 |
| max(a,b), 4 bits | 8 | 8 | no answer for k = 6, 7 in 300 s (the k = 5 run was stopped by hand after about 10 min) | encoder too weak at 8 inputs |
| ReLU of a 4-bit value | 4 | 3 | 3 (2 UNSAT) | trivial |
| ReLU((a+b) mod 2^n), n = 3 | 6 | 2n − 2 = 4 | 4 (3 UNSAT) | textbook is optimal |
| ReLU((a+b) mod 2^n), n = 4 | 8 | 6 | 4 UNSAT (267 s); 5, 6 timed out | open between 5 and 6 |
| sign bit of (a+b) mod 2^n, n = 3, 4 | 6, 8 | n − 1 | 2, 3 (k−1 UNSAT) | textbook is optimal |
| saturating signed add, n = 2, 3 | 4, 6 | — | 3, 5 (k−1 UNSAT) | n = 4 timed out |
| argmax of three 2-bit values | 6 | — | 3 UNSAT; 4, 5, 6 timed out | open |
| full 3×3-bit multiplier | 6 | — | 6…9 all timed out (one run may have been killed for memory) | open here |

Reading: the standard blocks are optimal or within one AND gate of optimal at the sizes we can
decide. The only saving found is one gate per max/min block (2n → 2n − 1 for n = 2, 3; whether
2n − 1 holds for all n is a small open question). For 8-bit max-pooling that would be at most
6 %. Sizes that matter in practice (8–64 bits) are far outside a truth-table encoding, so any
practical gain would have to come from optimal *slices* (e.g. a 2-bit slice with carry in/out)
used compositionally, and for comparison/addition the 1-AND-per-bit slice is already optimal.

### What our tools add; odds

Checked proofs (LRAT + Lean) for a table of exact values, in the style of the mc222 result. A
citable note is likely (~60 %): "MC(max_n) = 2n − 1 for n ≤ 3 (4?)", exact values for saturating
addition, ReLU-on-shares, small argmax, and a size/depth Pareto table. Practical uptake is
unlikely (≤ 10 %). Note that at least two other groups published exact-MC results with Lean in
the last three months; small multipliers are taken.

## 3. Ternary / low-bit CPU kernels  (rank 3)

### Problem and prior art (opened)

Matrix–vector product with weights in {−1,0,1} and int8 activations, as in BitNet b1.58.

* bitnet.cpp kernels I2_S (2 bits/weight, multiply-add), TL1 (2 weights → 4-bit index), TL2
  (3 weights → 5 bits, 1.67 bpw, mirror symmetry, `pshufb`): https://arxiv.org/html/2410.16144 ,
  https://aclanthology.org/2025.acl-long.457.pdf , https://github.com/microsoft/bitnet
* 5 trits per byte (1.6 bpw, 99.1 % of the entropy bound) with a 122-entry table held in four zmm
  registers and `vpermt2w` lookups; reported 704 Gop/s vs 555 Gop/s for AVX-512 VNNI on one Zen 5
  core at batch 256 (June 2026): https://github.com/tommyyliu/lut_mm ,
  https://silverriver.bearblog.dev/ternary-mm-avx512/
* `vpermi2b` decode + `vpdpbusd` kernel in another engine:
  https://github.com/shifulegend/project-zero/blob/master/docs/KERNEL_INTERNALS.md
* Redundant-segment reduction (a Four-Russians-style O(n²/log n) scheme with preprocessing), with
  speed-ups reported against NumPy/PyTorch baselines, not against SIMD ternary kernels:
  https://arxiv.org/html/2411.06360v3

So the lookup-table design space, including the one idea we had on the way in (5 trits per byte
indexed with an AVX-512 two-register permute), is already published and implemented.

### Kill tests run now

**K4. Kernel shoot-out** (`kern/tern_bench.c`, logs `results/tern_bench.log`,
`results/tern_bench_repeat.log`). Our own implementations, single thread, 4096×4096, one third
zeros, all outputs bit-identical to the scalar reference.

| kernel | bits/weight | time, ms (range over 5 runs; batch rows: one run) | Gop/s |
|---|---|---|---|
| dense int8, compiler-vectorised | 8 | 2.27–2.28 | 7.4 |
| 2-bit + `VPMADDUBSW` (AVX2, I2_S design) | 2 | 0.27–0.31 | 54–63 |
| 2-bit + `VPDPBUSD` (AVX-512 VNNI) | 2 | 0.20–0.26 | 65–84 |
| 5 trits/byte + `vpermt2w` table (AVX-512BW), our re-implementation | 1.6 | 0.27–0.29 | 57–63 |
| batch of 32 vectors: VNNI, 4 columns sharing the unpack | 2 | 4.40 | 122 |
| batch of 32 vectors: table of 243 batch-vectors per 5 inputs (Four Russians) | 1.6 | 4.86 | 110 |

Other shapes (2560×6912, 16384×4096, 50 % zeros) give the same ordering. All 2-bit and 1.6-bit
kernels are within a factor 1.35 of each other; on this Intel core the table kernel does not beat
VNNI (the published advantage was measured on Zen 5 with a row-blocked batch kernel, which ours is
not, so this is not a refutation). The weight stream runs at 16–21 GB/s, i.e. the kernels are
limited by reading the weights, and 1.6 bpw is already at 99 % of the entropy of uniform ternary
weights. There is no room for a large constant.

**K5. Shared-subexpression ("shortest linear program") floor** (`kern/slp_floor.c`, log
`results/slp_floor.log`). Counting: a program of A two-operand additions has at most (2(n+A))^(2A)
shapes and there are 3^(n²) matrices, so almost every ternary 4096×4096 matrix needs
A ≥ 654 053 additions (n²/25.7). A random program with that many scalar additions takes 1.04 ms
(0.45 ms if operands are kept within a 4096-node window), against 0.20–0.27 ms for the SIMD
kernels on the full matrix. An optimal addition chain for the whole matrix is therefore 2–5 times
slower than what ships, unless the trained weights are far from random, which we did not test
(no model weights on this machine).

### What our tools add; odds

Nothing specific: table construction, overflow-free flush intervals and packings are all trivial
to optimise by hand. Odds of a novel measurable gain from exact search: ~10 %. The overlap with
target 1 (proving these kernels exact) is the useful part.

## 4. Small fast matrix multiplication schemes for accelerators  (rank 4)

* Rank records move quickly through flip-graph search with public code: 5×5 in 93 and 6×6 in 153
  multiplications (https://arxiv.org/abs/2502.04514); many rectangular formats
  (https://arxiv.org/abs/2505.05896, https://arxiv.org/abs/2510.19787); commutative schemes
  (https://arxiv.org/abs/2506.22113); structured formats, with the explicit remark that optimising
  rank, additions and stability together is open (https://arxiv.org/abs/2511.10786). A GPU search
  reproduces the 4×4 record in seconds (https://percisely.xyz/flip-graph).
* Additions: heuristic common-subexpression elimination already applied to all known schemes up to
  6×6 (Laderman 3×3: 98 → 62 additions): https://eprint.iacr.org/2024/2063
* Production use: none found in CPU BLAS. Opened: AlphaTensor reports 10–20 % on 8192×8192 on one
  GPU/TPU (https://pmc.ncbi.nlm.nih.gov/articles/PMC9534758/); an independent study finds only
  one- and two-level Strassen pays, single-threaded and above size ~2500
  (https://ar5iv.labs.arxiv.org/html/2312.12732).
* Where "fewer multipliers" does matter: fixed-point accelerators. Winograd's 1968 inner product
  halves the number of multipliers in a systolic array (FIP/FFIP, 56×56 → 80×80 processing elements
  on the same FPGA): https://arxiv.org/abs/2311.12224

Our possible contribution: exact (SAT) minimisation of additions and operand bit-growth for a
fixed small scheme with coefficients in {−1,0,1}, as a hardware cost table. This is a "shortest
linear program" on matrices of about 23×9, at the edge of exact methods; the heuristic results
above are the bar. No kill test was run. Odds of a gain an accelerator designer would adopt: ~10 %.

## 5. Sorting and selection networks  (rank 5)

Optimal sorting networks are settled up to 12 inputs with formally checked certificates
(https://arxiv.org/html/2012.04400v3) and 13 inputs is claimed in an October 2026 preprint with a Lean 4 check
(arXiv 2610.00549, read at https://hexagonmath.org/pdf/2610.00549v2); depth is settled to 16 inputs
(https://arxiv.org/abs/1310.6271). Selection networks are studied mainly as SAT encodings of
cardinality constraints (https://ar5iv.labs.arxiv.org/html/1502.04551). Top-k in LLM sampling is
k ≈ 40 out of 10^5 logits on GPU, done by radix/partial sorts; comparator networks on ≤ 16 inputs
appear only as base cases of SIMD sorts. An exact table of optimal (n,k) selection networks for
n ≤ 12 is feasible for us and probably has gaps, but the practical effect is negligible. No kill
test run. Odds ~5 %.

## 6. Dropped: contraction order for einsum / tensor networks

Exact dynamic programming over connected subgraphs is already in the standard library
(https://dgasmith.github.io/opt_einsum/paths/dp_path/), ML einsums have a handful of operands, and
large networks use hypergraph partitioning (https://cotengra.readthedocs.io/en/latest/basics.html ,
LIPIcs SEA 2024 paper 27). Nothing for exact search to add.

## 7. What would NOT be novel

* The int16 accumulator overflows in bitnet.cpp, on x86 (issue 629) and ARM (issues 411, 525, 468),
  and the fold-interval speed-up (issue 628, intervals 10 and 16).
* That gemmlowp double rounding and single rounding differ, and that LiteRT mixes them (TensorFlow
  issue 25087, LiteRT issue 7441). Our SMT bound "they differ by at most 1" is a quick check of a
  fact that follows from the definitions; we did not look for it in the literature.
* Table-lookup ternary kernels in every form we considered: 2- and 3-weight `pshufb` tables (TL1,
  TL2, T-MAC), 5 trits per byte with AVX-512 permutes (lut_mm), `vpermi2b` decode (project-zero),
  Four-Russians-style preprocessing (RSR).
* Multiplicative complexity of: Hamming weight, comparison (n), addition, 2×2-bit multiplier (4),
  3-bit low-half multiplier (6), binary polynomial multiplication up to four terms (9), all
  functions on ≤ 6 inputs (single output).
* Sorting network optimality up to 12 (13 claimed) inputs; rank records for small matrix formats;
  CSE-reduced addition counts for known schemes; Winograd-inner-product accelerators.

Possibly new (not searched thoroughly, so treat as unverified): MC(max of two n-bit integers) =
2n − 1 for n = 2, 3, one below the standard comparison-plus-multiplexer block; exact values for
saturating addition (3 and 5 for n = 2, 3).

## 8. Files

* `mc/mcsat.py` — SAT encoder for k-AND circuits, with decoder and exhaustive verifier.
  `python3 mc/mcsat.py max3 5`. Job lists: `mc/jobs1.txt`, `mc/jobs2.txt`.
* `kern/tern_bench.c` — ternary kernels. `gcc -O3 -march=native -o tern_bench kern/tern_bench.c &&
  ./tern_bench 4096 4096 33` (needs AVX-512 BW/VNNI).
* `kern/slp_floor.c` — counting bound and timing of a random addition program (`-lm`).
* `requant/requant_z3.py` — requantisation models and SMT queries (needs the `z3` Python module).
* `requant/i16_accum_replica.c` — replica of the int16 accumulation schedule (`gcc -O2 -mavx2`).
* `results/` — raw logs of every number quoted above.

## 9. Limits of this report

* One afternoon; each area got one to four searches. "Not found" is not "does not exist".
* Timings are from a shared 4-vCPU VM, single thread, one CPU model; no AMD, no ARM.
* The 5-trit kernel and the overflow test are our re-implementations, not the upstream code.
* UNSAT results carry no proof; timeouts at 8 inputs show the encoder needs the symmetry
  reductions of `tools/mc222` before it can say anything about 4-bit blocks.
* No model weights were available, so nothing was measured on real BitNet matrices.
