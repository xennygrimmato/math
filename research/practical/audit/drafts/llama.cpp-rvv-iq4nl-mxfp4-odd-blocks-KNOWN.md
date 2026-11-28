<!-- DRAFT for the owner to review. Not posted. KNOWN defect: this is a possible comment asking to
reopen github.com/ggml-org/llama.cpp issue 29131 (closed as stale on 2026-11-11). PR 30643, which
fixes it, has not been merged. Do not file a new issue. -->

The bug is still present at `115deee8` (2026-11-28). The auto-close came from inactivity, not from a fix.

Affected functions, all in `ggml/src/ggml-cpu/arch/riscv/quants.c`:

* `ggml_vec_dot_iq4_nl_q8_0_vl128`, line 5501
* `ggml_vec_dot_iq4_nl_q8_0_vl256`, line 5556
* `ggml_vec_dot_mxfp4_q8_0_vl128`, line 6492
* `ggml_vec_dot_mxfp4_q8_0_vl256`, line 6547

Each still loops `for (; ib + 1 < nb; ib += 2)` with no scalar tail. The bug was introduced in #18859 (fbaa95bc, 2026-03-13). No other quantised `vec_dot` in `arch/*/quants.c` has this pattern without a tail loop. We checked every `ib + 1 < nb` loop in the x86, ARM, LoongArch, s390, WASM and RISC-V files.

One configuration that hits it in normal use: `-ctk iq4_nl` (IQ4_NL is an allowed K-cache type) with a model whose head size is 96, such as Phi-3/3.5-mini. Then `n = 96` and `nb = 3`, so the last 32 dimensions of every K·Q product are dropped. This happens on both VLEN paths, with or without flash attention.

The fix in #30643 (a scalar tail that reuses the generic per-block code) is the minimal one.
