// Shared helpers for the exhaustive float-kernel checks.
// All replicas in this directory are our own scalar models of algorithms read in upstream
// sources (file/lines/commit cited next to each model); no upstream code is compiled here.
#pragma once
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>

static inline float    f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static inline uint32_t u_of(float f)    { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline double   d_of(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }

// ulp of the binary32 grid at the magnitude of a real value r (given as double).
// Below 2^-126 the grid spacing is 2^-149 (subnormals); above FLT_MAX we use 2^104.
static inline double ulp32(double r) {
    double a = fabs(r);
    if (a < 0x1p-126) return 0x1p-149;
    int e; frexp(a, &e);            // a = m*2^e, m in [0.5,1)
    if (e > 128) e = 128;
    return ldexp(1.0, e - 1 - 23);
}

// error of float y against real reference r, in ulps of the binary32 grid at r.
// returns: NAN if exactly one of them is NaN; INFINITY if y is inf and r is not (or vice versa);
// 0 if both NaN or y == r.
static inline double ulp_err(float y, double r) {
    if (isnan(y) || isnan(r)) return (isnan(y) && isnan(r)) ? 0.0 : NAN;
    if (isinf(r) || isinf(y)) return ((double)y == r) ? 0.0 : INFINITY;
    return fabs((double)y - r) / ulp32(r);
}

// correctly rounded binary32 value of a double reference (one rounding: double->float).
// The double reference itself carries ~2^-29 relative error from the libm double routine,
// so a result within 2^-20 ulp of a rounding midpoint is flagged as ambiguous by callers.
static inline float cr32(double r) { return (float)r; }

// per-thread max tracker
typedef struct { double err; uint32_t at; float got; double ref; } maxrec;
static inline void maxrec_upd(maxrec *m, double e, uint32_t at, float got, double ref) {
    if (e > m->err || (e == m->err && at < m->at)) { m->err = e; m->at = at; m->got = got; m->ref = ref; }
}
static inline void maxrec_merge(maxrec *dst, const maxrec *src) {
    if (src->err > dst->err || (src->err == dst->err && src->at < dst->at)) *dst = *src;
}

// Enumeration idiom used in every file: 4096 blocks of 2^20 patterns, OpenMP dynamic schedule,
//   #pragma omp parallel for schedule(dynamic,1)
//   for (int64_t blk = 0; blk < 4096; ++blk) for (uint64_t k = 0; k < (1u<<20); ++k) { uint32_t u = blk<<20 | k; ... }
#define NBLK 4096
#define BLK  (1u << 20)
