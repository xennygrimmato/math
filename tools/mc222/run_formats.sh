#!/usr/bin/env bash
# Formats beyond <2,2,2> and <1,2,3> (README_formats.md).  Separate from run_all.sh / run_mm123.sh.
# Usage: ./run_formats.sh [ext_dir] [quick|full]
#   ext_dir: CaDiCaL rel-2.1.3 and lrat-check built there (run_all.sh builds them)
#   quick (default): everything except the three long SAT runs; full: also those
#                    (mm124x k=7, mm223 k=8, mm133x k=6; hours on 4 cores, see README_formats.md)
set -euo pipefail
cd "$(dirname "$0")"
EXT=${1:-$PWD/ext}
MODE=${2:-quick}
CAD=$EXT/cadical-2.1.3/build/cadical
CHK=$EXT/drat-trim/lrat-check
mkdir -p out/fmt/sat
cargo build --release
B=target/release/mc222
WB=target/release/mcwide

echo "== the wide program reproduces src/main.rs (per-root states identical)"
$WB mm222 5 --no-orbits | grep SUMMARY            # 10975 states, as main.rs
$WB mm123 4 --no-orbits | grep SUMMARY            # 10935 states
$WB mm123 5 --threads 4 > out/fmt/wide_mm123_k5.log
python3 - <<'EOF'
import re
def rd(p):
    return {int(m[1]): m.groups()[1:] for m in (re.match(r"root (\d+) plane \((\d+),(\d+)\) (\w+) states (\d+) helpers (\d+)", l) for l in open(p)) if m}
a, b = rd("results/exact_mm123_k5_orbits.log"), rd("out/fmt/wide_mm123_k5.log")
assert len(a) == 51 and a == b, "wide program differs from main.rs on mm123 k=5"
print("mm123 k=5: wide program = main.rs on all 51 roots (plane, verdict, states, helpers)")
EOF

echo "== orbit representatives: Python (orbits_formats.py) vs Rust"
python3 orbits_formats.py mm222 mm123 sq22 sym22 comm22 mm223 mm124 mm124x mm133 mm133x
cut -d' ' -f1-3 plane_orbits.txt | diff - out/fmt/py_plane_orbits_mm222.txt && echo "mm222: same as plane_orbits.txt"
diff plane_orbits_mm123.txt out/fmt/py_plane_orbits_mm123.txt && echo "mm123: same as plane_orbits_mm123.txt"
for p in mm223 mm124 mm124x mm133 mm133x; do
  $WB $p 1 --orbits-only | grep "^orbit" | sed -E 's/orbit [0-9]+ plane \(([0-9]+),([0-9]+)\) size ([0-9]+)/\1 \2 \3/' > out/fmt/rust_orbits_$p.txt
  diff out/fmt/rust_orbits_$p.txt plane_orbits_$p.txt && echo "$p: Rust and Python give the same representatives and sizes"
done

echo "== shared-structure formats, (A) exact search (src/main.rs)"
for c in "sq22 2" "sq22 3" "sym22 5" "sym22 6" "comm22 4" "comm22 5"; do
  set -- $c
  rm -f out/fmt/circuit_$1_$2.txt
  $B $1 $2 --out out/fmt/circuit_$1_$2.txt > out/fmt/exact_$1_k$2.log
  grep -E "RESULT|FOUND" out/fmt/exact_$1_k$2.log
  [ -f out/fmt/circuit_$1_$2.txt ] && python3 verify_circuit.py out/fmt/circuit_$1_$2.txt
done
for c in "sq22 2" "sym22 5" "comm22 4"; do
  set -- $c
  grep "^root" out/fmt/exact_$1_k$2.log | sort -k2 -n | sed -E 's/.*plane \(([0-9]+),([0-9]+)\).*/\1 \2/' > out/fmt/rust_reps_$1.txt
  cut -d' ' -f1,2 plane_orbits_$1.txt | diff - out/fmt/rust_reps_$1.txt && echo "$1: same representatives as orbits_formats.py"
done
python3 bilinear_sym22.py out/fmt/circuit_sym22_6_bilinear.txt && python3 verify_circuit.py out/fmt/circuit_sym22_6_bilinear.txt

echo "== matrix formats, (A) exact search (src/bin/mcwide)"
$WB mm124x 5 | grep RESULT; $WB mm124 5 --no-orbits | grep RESULT
$WB mm223 7 | grep RESULT;  $WB mm223 7 --no-orbits | grep RESULT
$WB mm133x 4 | grep RESULT
$WB mm124 8 --prefix "1,4;1,8;1,16;1,32" --out out/fmt/circuit_mm124_8_p4.txt | grep FOUND
python3 verify_circuit.py out/fmt/circuit_mm124_8_p4.txt
$WB mm133 9 --prefix "1,8;1,16;1,32;2,64;2,128;2,256" --out out/fmt/circuit_mm133_9_p6.txt | grep FOUND
python3 verify_circuit.py out/fmt/circuit_mm133_9_p6.txt
$WB mm223 11 --prefix "9,272;12,16;1,288;8,144;3,256;5,48;10,384;1,64;4,64" --out out/fmt/circuit_mm223_11_p9.txt | grep FOUND
python3 verify_circuit.py out/fmt/circuit_mm223_11_p9.txt
python3 verify_circuit.py results/circuit_mm124_8_naive.txt results/circuit_mm133_9_naive.txt results/circuit_mm223_11_strassen.txt

echo "== (B) SAT validation: circuits from scratch inside one cube, decoded and verified"
sat() { # args for gen_cnf.py
  python3 gen_cnf.py "$@" > out/fmt/sat/v.cnf
  r=$($CAD -q out/fmt/sat/v.cnf > out/fmt/sat/v.out; head -1 out/fmt/sat/v.out)
  echo "$* : $r"
  if [ "$r" = "s SATISFIABLE" ]; then
    python3 gen_cnf.py "$@" --decode out/fmt/sat/v.out > out/fmt/sat/circ_$1_$2.txt
    python3 verify_circuit.py out/fmt/sat/circ_$1_$2.txt
  fi
}
sat sq22 3 --helpers none; sat sym22 6 --helpers 0,1; sat comm22 5 --helpers 0,1
sat mm124 8 --helpers 0,1,2,3

echo "== (B) SAT + LRAT, all cubes"
python3 gen_cnf.py sq22 2 > out/fmt/sat/sq2.cnf          # k=2 < rem=3: one plain formula
$CAD -q --lrat=true --binary=false out/fmt/sat/sq2.cnf out/fmt/sat/sq2.lrat | head -1 || true
$CHK out/fmt/sat/sq2.cnf out/fmt/sat/sq2.lrat | grep VERIFIED; sha256sum out/fmt/sat/sq2.cnf out/fmt/sat/sq2.lrat
rm -f out/fmt/sat/sq2.lrat
run() { python3 run_sat_formats.py "$CAD" "$CHK" "$1" "$2" 4 > out/fmt/run_sat_$1_k$2.log; tail -n 3 out/fmt/run_sat_$1_k$2.log; }
run comm22 4; run sym22 5; run mm124x 5; run mm124x 6; run mm223 7; run mm133x 4; run mm133x 5
if [ "$MODE" = full ]; then
  run mm124x 7; run mm223 8; run mm133x 6
fi
python3 compare_formats.py
