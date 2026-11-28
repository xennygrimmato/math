#!/bin/bash
# Build and run every exhaustive check; results go to results/*.txt.
# Needs: gcc >= 12 with OpenMP, an x86-64 CPU with AVX2, FMA, F16C, AVX-512F/DQ and AVX512-BF16
# (bf16.c and vexp.c use the instructions themselves as independent references), python3 + numpy.
# Wall time on 4 cores: about 30 minutes in total. Memory: < 100 MB. No upstream code is built or run.
set -euo pipefail
cd "$(dirname "$0")"
BIN=${BIN:-$(mktemp -d)}
CF="-O2 -fopenmp -ffp-contract=off -Wall -Wno-unused-function -Wno-misleading-indentation"
gcc $CF -mavx2 -mf16c -mfma -o "$BIN/f16" src/f16.c -lm
gcc $CF -mavx2 -mf16c -mfma -shared -fPIC -o "$BIN/libf16.so" src/f16.c -lm
gcc $CF -mavx512f -mavx512bf16 -mavx512vl -o "$BIN/bf16" src/bf16.c -lm
gcc $CF -mavx2 -mfma -o "$BIN/vexp" src/vexp.c -lm
gcc $CF -mavx2 -mf16c -mfma -o "$BIN/act" src/act.c -lm
gcc $CF -mavx2 -mf16c -o "$BIN/quant" src/quant.c -lm
gcc $CF -o "$BIN/fp8" src/fp8.c -lm
gcc $CF -o "$BIN/others" src/others.c -lm
gcc -O2 -mfpmath=387 -std=gnu11 -c -o "$BIN/x87_replica.o" src/x87_replica.c
gcc $CF -o "$BIN/x87_check" src/x87_check.c "$BIN/x87_replica.o" -lm
mkdir -p results
for t in f16 bf16 vexp act quant fp8 others x87_check; do
  echo "== $t"; ( time "$BIN/$t" ) > "results/$t.txt" 2>&1; tail -3 "results/$t.txt"
done
python3 -I py/numpy_f16_check.py "$BIN/libf16.so" | tee results/f16_numpy.txt
python3 -I py/check_fexpa_table.py "${QEMU_SVE_HELPER:-}" | tee results/fexpa_table.txt || true
