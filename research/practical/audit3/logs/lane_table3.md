| kernel | n | a | b | exact range | verdict | margin / witness |
|---|---|---|---|---|---|---|
| ncnn ARM vmull_s8+vmlal_s8 / smull+smlal2 .8h (all int8 gemm/conv/rnn, no-dotprod and ARMv7) | 2 | [-127,127] | [-127,127] | [-32258,32258] | SAFE (z3 UNSAT) | 509 |
| ncnn LoongArch vmulwev_h_b+vmaddwod_h_b (gemm_int8, gemm_wq_int8) | 2 | [-127,127] | [-127,127] | [-32258,32258] | SAFE (z3 UNSAT) | 509 |
| ncnn MIPS __msa_dotp_s_h (gemm_int8, gemm_wq_int8) | 2 | [-127,127] | [-127,127] | [-32258,32258] | SAFE (z3 UNSAT) | 509 |
| ncnn ARM/x86/RVV/LA/MIPS single product in int16 (vmull_s8->vaddw, mullo_epi16, vwmul_vv_i16, vmul_h, mulv_h) | 1 | [-127,127] | [-127,127] | [-16129,16129] | SAFE (z3 UNSAT) | 16638 |
| ncnn x86 VNNI dpbusd with B+127 (u8 [0,254] x s8), 4 products into int32 (no 16-bit stage) | - | - | - | int32 only | SAFE (no 16-bit stage) | - |
| MNN ARM 16x4_Unit (arm64 smull+smlal2, arm32 vmull.s8+vmlal.s8), asym weights x asym acts | 2 | [-128,127] | [-128,127] | [-32512,32768] | UNSAFE (z3 SAT) | a=[-128, -128] b=[-128, -128] sum=32768 |
| MNN ARM 16x4_Unit, one operand clamped to >= -127 (proposed fix / calibration-tool models) | 2 | [-127,127] | [-128,127] | [-32512,32512] | SAFE (z3 UNSAT) | 255 |
| MNN ARM 16x4_w4_Unit (int4 weights [0,15]) x asym acts | 2 | [0,15] | [-128,127] | [-3840,3810] | SAFE (z3 UNSAT) | 28928 |
| MNN ARM Gemmint8to32_8x4 (TFQuantizedConv2D; weight -128 rewritten to -127, line 234-237) | 2 | [-127,127] | [-128,127] | [-32512,32512] | SAFE (z3 UNSAT) | 255 |
| MNN AVX2 _Unit_Fast maddubs pair, u8 acts [0,255] x 7-bit weights [-64,63] | 2 | [0,255] | [-64,63] | [-32640,32130] | SAFE (z3 UNSAT) | 128 |
| MNN AVX2 _Unit_Fast maddubs pair if weights were full 8-bit (nbits guard removed) | 2 | [0,255] | [-128,127] | [-65280,64770] | UNSAFE (z3 SAT) | a=[250, 192] b=[35, 126] sum=32942 |
| MNN AVX-512 NO_VNNI 4_4_64 (alternate bytes zeroed: one product per maddubs lane) | 1 | [0,255] | [-128,127] | [-32640,32385] | SAFE (z3 UNSAT) | 128 |
| MNN AVX-512 NO_VNNI 4_4_64_7bit maddubs pair, 7-bit weights | 2 | [0,255] | [-64,63] | [-32640,32130] | SAFE (z3 UNSAT) | 128 |
| MNN AVX2/SSE _w4 maddubs pair, u8 acts x int4 weights [0,15] | 2 | [0,255] | [0,15] | [0,7650] | SAFE (z3 UNSAT) | 25117 |
| MNN RVV 16x4_Unit vwmul_vv_i16 then vwredsum (one product per lane) | 1 | [-128,127] | [-128,127] | [-16256,16384] | SAFE (z3 UNSAT) | 16383 |

MNN 2-product lane, operands in [-128,127]: overflow other than all four = -128? unsat (unsat = no)
