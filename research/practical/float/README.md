# Exhaustive checks of small float kernels in LLM inference runtimes

Companion code for `findings.md`. Every check enumerates the whole input space (2^16 half/bf16 values or all 2^32
binary32 bit patterns) on a multi-core x86-64 machine with OpenMP.

**What is run here is ours.** No upstream code is compiled or executed. Each `src/*.c` file contains our scalar models
of algorithms read in upstream sources (file, lines and commit are cited at the top of each model), written with the
documented semantics of each instruction (`fmaf` for fused operations, separate roundings for unfused ones, saturation
and NaN rules from the ISA manuals). Where this machine has the instruction itself (F16C, FMA, AVX2, AVX-512 `scalef`,
AVX512-BF16), our own intrinsics code is used as an independent reference for the x86 models. Some models are close
transcriptions of short upstream functions (llama.cpp and FP16 are MIT-licensed, ncnn BSD-3, XNNPACK BSD-3); no other
upstream text is stored.

| file | what |
|---|---|
| `src/common.h` | bit casts, ulp-error helper, max tracker |
| `src/f16.c` | fp32↔fp16: integer RNE reference, F16C, ggml portable path (also under FTZ/DAZ and an x87 model), s390 lane model, NaN policy |
| `src/x87_replica.c`, `src/x87_check.c` | the portable fp32→fp16 compiled with `-mfpmath=387` vs the long-double model in `f16.c` |
| `py/numpy_f16_check.py` | numpy cross-check of the fp16 reference over 2^32 (loads `f16.c` as a shared object) |
| `src/bf16.c` | fp32→bf16: ggml scalar, AVX512-BF16 model and instruction |
| `src/vexp.h`, `src/vexp.c` | the 9 `expf` variants (NEON, SVE, AVX2/SSE2+FMA, VXE, RVV, SSE2 no FMA, AVX-512, SVE FEXPA, glibc) |
| `src/act.c` | SiLU, GELU-quick, GELU and its fp16 tables, expm1, softplus |
| `src/quant.c` | Q8_0/Q8_1 element quantiser on 9 architectures, Q8_K, `nearest_int` |
| `src/fp8.c` | FP8 E4M3 and UE4M3 encoders |
| `src/others.c` | ncnn fp16/bf16, XNNPACK bf16 |
| `py/check_fexpa_table.py` | FEXPA coefficient table vs the Arm pseudocode table (as text from QEMU) |
| `results/` | outputs of the last run |
| `drafts/` | draft issue texts (nothing was filed) |

Run: `./run.sh` (about 35 minutes on 4 cores, < 100 MB of memory, no disk beyond the binaries). It needs gcc with
OpenMP, an x86-64 CPU with AVX2/FMA/F16C/AVX-512F/DQ/AVX512-BF16, and python3 with numpy. All C files must be built with
`-ffp-contract=off` (the models rely on the compiler not fusing operations).
