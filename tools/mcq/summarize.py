#!/usr/bin/env python3
"""Summary table of scan files (TSV written by `mcq scan` / `scanfile`, or their journals).

For each file: number of spaces, histogram of the defect MC_q - m, how the equality MC = MC_q
was established for the spaces of each defect, and the exceptions.
  defect 0      nothing to prove (MC >= m)
  LB            restriction lower bound equals MC_q (Lemma R; uses the result for n - 1 variables)
  SEARCH        exhaustive search found no circuit with MC_q - 1 AND gates
  COUNTEREXAMPLE  a circuit with MC_q - 1 gates exists
  ABORTED       search stopped at the state limit (undecided)
usage: summarize.py file ...
"""
import sys
from collections import Counter, OrderedDict

print("| file | n | m | spaces | max MC_q | defect 0 | defect 1 (LB / search) | defect 2 (LB / search) | defect >= 3 (LB / search) | counterexamples | undecided |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for path in sys.argv[1:]:
    rows = OrderedDict()
    for l in open(path):
        w = l.rstrip("\n").split("\t")
        if len(w) >= 11 and w[0].isdigit():
            rows[(int(w[1]), w[3])] = w          # a later line for the same space replaces an earlier one
    by_m = {}
    for (m, _), w in rows.items():
        by_m.setdefault(m, []).append(w)
    for m in sorted(by_m):
        ws = by_m[m]
        n = ws[0][0]
        c = Counter()
        for w in ws:
            d = int(w[5]) - m
            c[(min(d, 3), w[8])] += 1
        cell = lambda d: f"{c[(d, 'LB')]} / {c[(d, 'SEARCH')]}"
        cex = sum(v for (d, r), v in c.items() if r == "COUNTEREXAMPLE")
        und = sum(v for (d, r), v in c.items() if r == "ABORTED")
        d0 = sum(v for (d, r), v in c.items() if d == 0)
        print(f"| {path.split('/')[-1]} | {n} | {m} | {len(ws)} | {max(int(w[5]) for w in ws)} | {d0} | {cell(1)} | {cell(2)} | {cell(3)} | {cex} | {und} |")
