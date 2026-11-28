#!/bin/sh
# Re-runs the parts that take minutes and prints the commands for the long runs.
# usage: ./run_all.sh [ext_dir]   (ext_dir: CaDiCaL 2.1.3 and drat-trim as built by the first
#                                  lines of tools/mc222/run_all.sh; only needed for the SAT part)
set -e
cd "$(dirname "$0")"
EXT=${1:-}
cargo build --release
B=target/release/mcq
mkdir -p out

echo "== 1. the counterexample (self-contained; then the circuit files with two evaluators)"
python3 cex_check.py
python3 verify_generic.py results/cex_circuit.txt results/cex_circuit_as_found.txt results/obuchi_circuit.txt
python3 anf_check.py results/cex_circuit.txt | tail -1
$B mcq 6 2082,808,418,201 | sed -n 2p

echo "== 2. Lemma Q, two implementations"
$B lemmaq 6 | tail -1
python3 lemma_q.py 3 4 6 | tail -3

echo "== 3. all spaces in 3, 4, 5 variables: orbits, MC_q, restriction bound, search"
for n in 3 4 5; do
  for m in $(seq 1 $((n*(n-1)/2))); do
    $B scan $n $m > out/scan_n${n}_m$m.tsv 2> out/scan_n${n}_m$m.log
  done
  { head -1 out/scan_n${n}_m1.tsv; for m in $(seq 1 $((n*(n-1)/2))); do tail -n +2 out/scan_n${n}_m$m.tsv; done; } > out/scan_n$n.tsv
  cut -f1-9 out/scan_n$n.tsv > out/a.tmp; cut -f1-9 results/scan_n$n.tsv > out/b.tmp
  cmp out/a.tmp out/b.tmp && echo "n=$n: identical to results/scan_n$n.tsv (columns 1-9)"
done
python3 summarize.py out/scan_n3.tsv out/scan_n4.tsv out/scan_n5.tsv
echo "-- second implementation of MC_q and of the bound; second orbit count"
python3 check_mcq.py out/scan_n3.tsv out/scan_n4.tsv out/scan_n5.tsv | tail -1
for nm in "4 1" "4 2" "4 3" "5 1" "5 2" "5 3"; do set -- $nm; $B orbits $1 $2 > out/orbits_n$1_m$2.txt 2>/dev/null; python3 orbits_check.py $1 $2 out/orbits_n$1_m$2.txt | tail -1; done

echo "== 4. n = 6: recompute MC_q and the bound of the recorded tables (second implementation)"
python3 check_mcq.py results/scan_n6_m3.tsv results/scan_bilin_2x4.tsv results/scan_bilin_3x3.tsv | tail -1
python3 summarize.py results/scan_n6_m3.tsv results/scan_bilin_2x4.tsv results/scan_bilin_3x3.tsv

echo "== 5. bilinear maps 2x4 (85 classes; the 3x3 scan takes about 10 minutes, see below)"
for m in 1 2 3 4 5 6 7 8; do $B bilin 2 4 $m 2>/dev/null; done > out/bilin_2x4_all.txt
$B scanfile 6 out/bilin_2x4_all.txt --threads 2 --greedy > out/scan_bilin_2x4.tsv 2> out/scan_bilin_2x4.log
tail -1 out/scan_bilin_2x4.log

echo "== 6. structured families"
python3 families.py

if [ -n "$EXT" ]; then
  CAD=$EXT/cadical-2.1.3/build/cadical; CHK=$EXT/drat-trim/lrat-check
  echo "== 7. SAT with checked proofs: all spaces in <= 5 variables (about 12 minutes), and MC >= 6 for the counterexample"
  rm -f out/sat_n3_n4.tsv out/sat_n5.tsv out/cex_k5.tsv
  python3 run_sat_forms.py $CAD $CHK out/sat_n3_n4.tsv --workers 2 out/scan_n3.tsv out/scan_n4.tsv | tail -1
  python3 run_sat_forms.py $CAD $CHK out/sat_n5.tsv --workers 2 out/scan_n5.tsv | tail -1
  printf '6\t4\t0\t2082,808,418,201\t0\t6\t6\t0\tX\t0\t0\n' > out/cex_k5_row.tsv
  python3 run_sat_forms.py $CAD $CHK out/cex_k5.tsv --workers 1 out/cex_k5_row.tsv | tail -1
fi

cat <<'EOT'
== long runs, not started by this script
 n = 6, m = 3 (covering set of 169 spaces; about 40 minutes; one space does not finish, see README):
   $B reps6 3 > out/reps_n6_m3.txt ; $B scanfile 6 out/reps_n6_m3.txt --journal out/j3 > out/scan_n6_m3.tsv
   python3 run_sat_forms.py <cadical> <lrat-check> out/sat_n6_m3.tsv --min-defect 2 results/scan_n6_m3.tsv    (508 cubes, 10 minutes; it skips nothing, so remove the row of space 4025,2029,1fde first: its unrestricted cubes are slow)
   the last space: gen_cnf_forms.py "6:x2x4;x0x1+x2x5+x3x4;x0x5+x1x2+x1x4+x2x3" 5 --root 4,16 --helpers i,j  for {i,j} in {1,2,3,4}
 n = 6, m = 4 (11 089 spaces; about 1 hour with --limit 300000, which leaves 217 undecided):
   $B reps6 4 > out/reps_n6_m4.txt ; $B scanfile 6 out/reps_n6_m4.txt --limit 300000 --journal out/j4 > out/scan_n6_m4.tsv
 bilinear 3x3 (495 classes, 10 minutes):
   for m in 1..9: $B bilin 3 3 m ; $B scanfile 6 <list> --greedy
 MC_q >= 7 by SAT (6 minutes, 1.3 GB proof):
   gen_cnf_forms.py "6:x0x1+x2x3;x0x4+x2x5;x0x4+x0x5+x2x4;x0x2+x1x4+x3x5" 6 --quadratic --helpers 0,1
EOT
