| kernel | source (llama.cpp 115deee8 unless noted) | arch | n | a | b | extra | exact range | verdict | margin |
|---|---|---|---|---|---|---|---|---|---|
| x86 Q1_0 | arch/x86/quants.c:569-604 | AVX2/AVX/SSSE3 | 2 | [1,1] | [-127,127] | [0,0] | [-254,254] | SAFE (z3 UNSAT) | 32513 |
| x86 Q2_0 | arch/x86/quants.c:719-733 | AVX2 | 2 | [0,3] | [-128,127] | [-256,256] | [-1024,1018] | SAFE (z3 UNSAT) | 31744 |
| x86 Q4_0 AVX2 | arch/x86/quants.c:800-821 | AVX2 | 2 | [0,8] | [-127,127] | [0,0] | [-2032,2032] | SAFE (z3 UNSAT) | 30735 |
| x86 Q4_0 AVX | arch/x86/quants.c:824-849 | AVX | 4 | [0,8] | [-127,127] | [0,0] | [-4064,4064] | SAFE (z3 UNSAT) | 28703 |
| x86 Q4_1/Q5_1 | arch/x86/quants.c:957-988,1321-1343 | AVX2/AVX | 2 | [0,31] | [-128,127] | [0,0] | [-7936,7874] | SAFE (z3 UNSAT) | 24832 |
| x86 Q5_0 | arch/x86/quants.c:1241-1261 | AVX2/AVX | 2 | [0,16] | [-127,127] | [0,0] | [-4064,4064] | SAFE (z3 UNSAT) | 28703 |
| x86 Q8_0 | arch/x86/quants.c:1407-1422 | AVX2/AVX | 2 | [0,128] | [-127,127] | [0,0] | [-32512,32512] | SAFE (z3 UNSAT) | 255 |
| x86 Q8_0 (y=-128) | arch/x86/quants.c:122-133 | AVX2 | 2 | [0,128] | [-128,127] | [0,0] | [-32768,32512] | SAFE (z3 UNSAT) | 0 |
| x86 MXFP4/NVFP4 | arch/x86/quants.c:1017-1143 | AVX2/AVX | 2 | [0,12] | [-127,127] | [0,0] | [-3048,3048] | SAFE (z3 UNSAT) | 29719 |
| x86 IQ4_NL/IQ4_XS | arch/x86/quants.c:4002-4190 | AVX2/AVX | 2 | [0,127] | [-127,127] | [0,0] | [-32258,32258] | SAFE (z3 UNSAT) | 509 |
| x86 IQ2_* | arch/x86/quants.c:2742-3340 | AVX2/AVX | 2 | [0,43] | [-127,127] | [0,0] | [-10922,10922] | SAFE (z3 UNSAT) | 21845 |
| x86 IQ3_* | arch/x86/quants.c:3342-3675 | AVX2/AVX | 2 | [0,62] | [-127,127] | [0,0] | [-15748,15748] | SAFE (z3 UNSAT) | 17019 |
| x86 TQ1_0 | arch/x86/quants.c:1470-1577 | AVX2 | 16 | [0,2] | [-127,127] | [-2032,2032] | [-6096,6096] | SAFE (z3 UNSAT) | 26671 |
| x86 TQ2_0 | arch/x86/quants.c:1602-1643 | AVX2 | 16 | [0,3] | [-127,127] | [-2032,2032] | [-8128,8128] | SAFE (z3 UNSAT) | 24639 |
| x86 Q2_K | arch/x86/quants.c:1668-1728 | AVX2/AVX | 2 | [0,3] | [-127,127] | [0,0] | [-762,762] | SAFE (z3 UNSAT) | 32005 |
| x86 Q3_K | arch/x86/quants.c:1933-1946 | AVX2/AVX | 2 | [0,3] | [-127,127] | [-1016,1016] | [-1778,1778] | SAFE (z3 UNSAT) | 30989 |
| x86 Q4_K | arch/x86/quants.c:2120-2297 | AVX2/AVX | 2 | [0,15] | [-127,127] | [0,0] | [-3810,3810] | SAFE (z3 UNSAT) | 28957 |
| x86 Q5_K | arch/x86/quants.c:2298-2507 | AVX2/AVX | 2 | [0,31] | [-127,127] | [0,0] | [-7874,7874] | SAFE (z3 UNSAT) | 24893 |
| x86 Q6_K | arch/x86/quants.c:2565-2579 | AVX2/AVX | 2 | [0,63] | [-127,127] | [0,0] | [-16002,16002] | SAFE (z3 UNSAT) | 16765 |
| x86 repack Q4_K gemv/gemm | arch/x86/repack.cpp:1625-1649,2366-2393 | AVX2/AVX512 | 16 | [0,15] | [-127,127] | [0,0] | [-30480,30480] | SAFE (z3 UNSAT) | 2287 |
| x86 repack Q4_K (y=-128) | arch/x86/repack.cpp:1625-1649 | AVX2/AVX512 | 16 | [0,15] | [-128,127] | [0,0] | [-30720,30480] | SAFE (z3 UNSAT) | 2048 |
| x86 repack Q2_K | arch/x86/repack.cpp:1925-1985 | AVX2/AVX512 | 8 | [0,3] | [-127,127] | [0,0] | [-3048,3048] | SAFE (z3 UNSAT) | 29719 |
| ARM TQ1_0 no-dotprod | arch/arm/quants.c:1706-1791 | NEON v8.0 | 32 | [0,2] | [-127,127] | [-4064,4064] | [-12192,12192] | SAFE (z3 UNSAT) | 20575 |
| ARM TQ2_0 no-dotprod | arch/arm/quants.c:1871-1902 | NEON v8.0 | 32 | [0,3] | [-127,127] | [-4064,4064] | [-16256,16256] | SAFE (z3 UNSAT) | 16511 |
| ARM repack Q4_0 4x8 no-dotprod | arch/arm/repack.cpp:418-450,3130-3177 | NEON v8.0 | 8 | [-8,7] | [-127,127] | [0,0] | [-8128,8128] | SAFE (z3 UNSAT) | 24639 |
| ARM repack Q8_0 4x8 no-dotprod | arch/arm/repack.cpp:2064-2087,5815-5838 | NEON v8.0 | 2 | [-128,127] | [-127,127] | [0,0] | [-32512,32512] | SAFE (z3 UNSAT) | 255 |
| ARM vdotq emulation | ggml-cpu-impl.h:310-315 | NEON v8.0 | 1 | [-128,127] | [-128,127] | [0,0] | [-16256,16384] | SAFE (z3 UNSAT) | 16383 |
| LoongArch lasx_madd_h_b | arch/loongarch/quants.c:303-308 | LASX | 2 | [-128,127] | [-127,127] | [0,0] | [-32512,32512] | SAFE (z3 UNSAT) | 255 |
| POWER mule+mulo pair | arch/powerpc/quants.c:188-2266 | VSX | 2 | [-127,127] | [-127,127] | [0,0] | [-32258,32258] | SAFE (z3 UNSAT) | 509 |
| POWER Q5_0 | arch/powerpc/quants.c:394-397 | VSX | 4 | [-16,15] | [-127,127] | [0,0] | [-8128,8128] | SAFE (z3 UNSAT) | 24639 |
| s390 Q3_K | arch/s390/quants.c:846-864 | VXE | 2 | [-4,3] | [-127,127] | [0,0] | [-1016,1016] | SAFE (z3 UNSAT) | 31751 |
| RVV IQ4_NL vl256 | arch/riscv/quants.c:5578-5581 | RVV>=256 | 2 | [-127,127] | [-127,127] | [0,0] | [-32258,32258] | SAFE (z3 UNSAT) | 509 |
| RVV TQ2_0 | arch/riscv/quants.c:6337-6438 | RVV | 4 | [-1,2] | [-127,127] | [0,0] | [-1016,1016] | SAFE (z3 UNSAT) | 31751 |
| RVV repack Q4_K 16x1 | arch/riscv/repack.cpp:338-345 | RVV 256 | 16 | [0,15] | [-127,127] | [0,0] | [-30480,30480] | SAFE (z3 UNSAT) | 2287 |
| RVV repack Q4_0 16x1 | arch/riscv/repack.cpp:238-246 | RVV 256 | 16 | [-8,7] | [-127,127] | [0,0] | [-16256,16256] | SAFE (z3 UNSAT) | 16511 |
| RVV Q4_K vl256 | arch/riscv/quants.c:2034-2051 | RVV>=256 | 32 | [0,15] | [-127,127] | [0,0] | [-60960,60960] | UNSAFE (z3 witness) | exceeds by 28193 |
| bitnet TL1 (BK<=128) | preset_kernels/*/bitnet-lut-kernels-tl1.h | NEON | 64 | [-1,1] | [-254,254] | [0,0] | [-16256,16256] | SAFE (z3 UNSAT) | 16511 |
| bitnet TL2 (BK<=192) | preset_kernels/*/bitnet-lut-kernels-tl2.h | AVX2 | 64 | [-1,1] | [-381,381] | [0,0] | [-24384,24384] | SAFE (z3 UNSAT) | 8383 |
