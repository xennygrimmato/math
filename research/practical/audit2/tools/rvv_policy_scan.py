#!/usr/bin/env python3
"""Heuristic scan of an RVV intrinsics C file for accumulators that are updated with
different vl values, or with masked (_m, tama) variants, inside one function.  Under the
RVV C intrinsic spec (rvv-intrinsic-doc, 'Policy'): no suffix = tail agnostic, _m = tail
agnostic + mask agnostic; agnostic elements are indeterminate.  An accumulator X updated as
X = op(X, ..., vl_small) and later read with vl_large, or X = op_m(mask, X, ...) where the
masked-off elements are later read, relies on undisturbed behaviour that the default policy
does not guarantee.  Output: function, variable, the set of vl arguments, whether a _m form
is used.  Reading aid only; every hit is checked by hand."""
import re, sys
src = open(sys.argv[1]).read().split('\n')
fn = None; acc = {}
def flush():
    for v, d in acc.items():
        vls = sorted(set(d['vl']))
        if len(vls) > 1 or d['m']:
            print(f"{fn[1]}:{fn[0]} var={v} vls={vls} masked_tama={d['m']} lines={d['lines'][:6]}")
pat = re.compile(r'^\s*(?:v\w+_t\s+)?(\w+)\s*=\s*__riscv_(\w+?)\(\s*(?:(\w+)\s*,\s*)?(\w+)\s*,(.*),\s*([\w\d]+)\s*\)\s*;')
for i, line in enumerate(src, 1):
    m = re.match(r'^(?:static\s+)?(?:NOINLINE\s+)?void\s+(\w+)\(', line)
    if m:
        if fn: flush()
        fn = (m.group(1), i); acc = {}
        continue
    m = pat.match(line)
    if not m or not fn: continue
    var, op, a1, a2, rest, vl = m.groups()
    masked = op.endswith('_m')
    dst_in = (a2 == var) or (a1 == var)
    if dst_in and any(k in op for k in ('macc', 'vadd', 'vsub', 'vwadd', 'vnmsac', 'vmadd', 'redsum')):
        d = acc.setdefault(var, {'vl': [], 'm': False, 'lines': []})
        d['vl'].append(vl); d['m'] |= masked and not op.endswith(('_mu', '_tumu', '_tum')); d['lines'].append(i)
if fn: flush()
