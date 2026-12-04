#!/usr/bin/env python3
"""
Numerical sanity check for research/primes-constellations/notes.md.

Everything after the construction of the coefficient tables is EXACT integer
arithmetic.  The tables are the "certified tables" of Hexagon 2612.00123,
Definition 5.1, with the paper's own parameters

    M = 35*beta + 185,   p = 7*beta + 32,   t = 7*beta + 25,

built here by rounding high-precision mpmath values (tolerance 2/2^p; the
check `table_ok` measures the actual distance at a much higher precision).

For an evaluation point a/q in [1,2] the evaluator numerator is

    Num_h(a/q) = sum_l R_l * kappa_l,       value = Num / s,   s = M 2^(p+t),
    kappa_l    = sgn(X) floor(2^(t+p) q |X| / D) - i sgn(Y) floor(2^(t+p) q |Y| / D),
    X = U q - 2^p a,  Y = V q,  D = X^2 + Y^2,  P_l = U + iV      (Lemma 5.7).

The approximate prime indicator (numerator over s^4) is, by distributivity
(an exact identity on the approximants),

    Pnum(n) = - NumI(n) * A(n) * sum_{d | n, d < n} A(d) * NumL(n/d),
    A(d)    = sum_{y in Units(d)} NumE(d + y, d),     Units(1) = {0}.

Checks:
  1. the exact identity (no approximation) for pi_2, r(N), n^2+1, gap = g,
     with exact Ramanujan sums (integers) and floating logs: sanity only;
  2. twin primes: floor((2 Re Z + s^8) / (2 s^8)) == pi_2(N') for all N' <= N;
  3. Goldbach: the same rounding gives r(N') for all 4 <= N' <= N;
  4. #{n <= X : n^2 + 1 prime};
  5. consecutive primes at distance exactly g (inclusion-exclusion);
  6. the indicator-level bound |Ptilde(n) - 1_P(n)| <= n^2 (12+10 beta) 2^(-6 beta - 6);
  7. the 8-factor "partitioned expansion" (Lemma 7.2 for 8 factors) for the
     doubled system at a tiny N with scaled-down tables (M = 3):
        Z = sum_q gamma(q) * #(q),
     where #(q) are natural-number counts of the doubled constraint system.

Usage:  python3 check.py [N] [X]      (defaults N = 400, X = 36)
"""
import sys
import time
from math import gcd, log
from itertools import product

import mpmath as mp


# ----------------------------------------------------------------- utilities
def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return s


def units(d):
    return [0] if d == 1 else [x for x in range(1, d) if gcd(x, d) == 1]


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def round_half(num_re, den):
    """floor(num_re/den + 1/2) for integers, den > 0."""
    return (2 * num_re + den) // (2 * den)


# -------------------------------------------------------------------- tables
class Tables:
    """Certified tables at precision beta, for L_j (j<=beta), I_j (1<=j<=beta), E."""

    def __init__(self, beta, M=None, p=None, t=None):
        self.beta = beta
        self.M = M if M is not None else 35 * beta + 185
        self.p = p if p is not None else 7 * beta + 32
        self.t = t if t is not None else 7 * beta + 25
        self.s = self.M * 2 ** (self.p + self.t)
        mp.mp.prec = self.p + 96
        c, r = mp.mpf(3) / 2, mp.mpf(3) / 4
        self.z = [c + r * mp.expjpi(mp.mpf(2 * l) / self.M) for l in range(self.M)]
        sc = mp.mpf(2) ** self.p
        rnd = lambda w: (int(mp.nint(mp.re(w) * sc)), int(mp.nint(mp.im(w) * sc)))
        self.P = [rnd(z) for z in self.z]
        self.c = c
        self.sc = sc
        self._R = {}
        self.max_table_err = mp.mpf(0)  # in units of 2^-p

    def R(self, kind, j=0):
        key = (kind, j)
        if key not in self._R:
            mp.mp.prec = self.p + 96
            out = []
            for z in self.z:
                if kind == "E":
                    h = mp.expjpi(2 * (z - 1))
                elif kind == "L":
                    h = j * mp.log(2) + mp.log(z)
                elif kind == "I":
                    h = 1 / (j * mp.log(2) + mp.log(z))
                rho = h * (z - self.c)
                R = (int(mp.nint(mp.re(rho) * self.sc)), int(mp.nint(mp.im(rho) * self.sc)))
                err = abs(mp.mpc(R[0], R[1]) - rho * self.sc)
                self.max_table_err = max(self.max_table_err, err)
                out.append(R)
            self._R[key] = out
        return self._R[key]

    def kernels(self, a, q):
        """List of kappa_l (Gaussian integers) at the point a/q, plus sign bits."""
        p, t = self.p, self.t
        out = []
        for (U, V) in self.P:
            X = U * q - (a << p)
            Y = V * q
            D = X * X + Y * Y
            sh = q << (t + p)
            kre = (sh * abs(X)) // D
            kim = (sh * abs(Y)) // D
            out.append(((kre if X >= 0 else -kre), (-kim if Y > 0 else kim)))
        return out

    def num(self, kind, j, a, q):
        R = self.R(kind, j)
        re = im = 0
        for (rr, ri), (kr, ki) in zip(R, self.kernels(a, q)):
            re += rr * kr - ri * ki
            im += rr * ki + ri * kr
        return (re, im)


class Indicator:
    """Numerators Pnum(n) of the approximate prime indicator, over s^4."""

    def __init__(self, tab):
        self.tab = tab
        self._A = {}
        self._P = {}

    def A(self, d):
        if d not in self._A:
            acc = (0, 0)
            for y in units(d):
                acc = gadd(acc, self.tab.num("E", 0, d + y, d))
            self._A[d] = acc
        return self._A[d]

    def numL(self, m):
        j = m.bit_length() - 1
        return self.tab.num("L", j, m, 1 << j)

    def numI(self, n):
        k = n.bit_length() - 1
        return self.tab.num("I", k, n, 1 << k)

    def P(self, n):
        if n < 2:
            return (0, 0)
        if n not in self._P:
            inner = (0, 0)
            for d in range(1, n):
                if n % d == 0:
                    inner = gadd(inner, gmul(self.A(d), self.numL(n // d)))
            v = gmul(gmul(self.numI(n), self.A(n)), inner)
            self._P[n] = (-v[0], -v[1])
        return self._P[n]


# --------------------------------------------------------------------- checks
def exact_identity_check(N):
    """Check 1: the identity with exact Ramanujan sums and float logs."""
    pr = sieve(N + 8)

    def mu(n):
        # Ramanujan: mu(n) = sum_{x in Units(n)} e(x/n); computed exactly as an
        # integer through the classical evaluation by Moebius inversion of
        # sum_{a | n} c(a) = [n = 1].
        c = {}
        for a in range(1, n + 1):
            if n % a == 0:
                c[a] = (1 if a == 1 else 0) - sum(c[b] for b in c if a % b == 0 and b < a)
        return c[n]

    def ind(n):
        if n < 2:
            return 0.0
        lam = sum(mu(d) * log(n // d) for d in range(1, n + 1) if n % d == 0)
        return -mu(n) * lam / log(n)

    I = [ind(n) for n in range(N + 8)]
    worst = max(abs(I[n] - pr[n]) for n in range(N + 8))
    tw = sum(I[n] * I[n + 2] for n in range(2, N + 1))
    gb = sum(I[n] * I[N - n] for n in range(2, N - 1))
    tw_true = sum(1 for n in range(2, N + 1) if pr[n] and pr[n + 2])
    gb_true = sum(1 for n in range(2, N - 1) if pr[n] and pr[N - n])
    print(f"[1] exact identity (float logs), N={N}: max|ind-1_P|={worst:.2e}; "
          f"twin sum={tw:.9f} (true {tw_true}); Goldbach r({N})={gb:.9f} (true {gb_true})")
    assert round(tw) == tw_true and round(gb) == gb_true and worst < 1e-9


def twin_goldbach_check(N):
    beta = (N + 2).bit_length()
    while (1 << beta) < N + 2:
        beta += 1
    beta = max(beta, N.bit_length() + 1)  # the machines use b(N)+1
    tab = Tables(beta)
    ind = Indicator(tab)
    pr = sieve(N + 8)
    t0 = time.time()
    P = [ind.P(n) for n in range(N + 3)]
    s4 = tab.s ** 4
    s8 = s4 * s4
    print(f"[tables] beta={beta} M={tab.M} p={tab.p} t={tab.t}; "
          f"indicator numerators for n<={N+2} in {time.time()-t0:.1f}s; "
          f"max table error = {float(tab.max_table_err):.3f} * 2^-p (tolerance 2)")
    assert tab.max_table_err < 2

    # check 6: indicator-level bound
    mp.mp.prec = 400
    worst_ratio = mp.mpf(0)
    worst_err = mp.mpf(0)
    eps = (12 + 10 * beta) * mp.mpf(2) ** (-(6 * beta + 6))
    for n in range(2, N + 3):
        e = abs(mp.mpc(P[n][0], P[n][1]) / s4 - pr[n])
        worst_err = max(worst_err, e)
        worst_ratio = max(worst_ratio, e / (n * n * eps))
    print(f"[6] max_n |Ptilde(n)-1_P(n)| = 2^{float(mp.log(worst_err, 2)):.1f};  "
          f"max ratio to the bound n^2(12+10b)2^(-6b-6) = {float(worst_ratio):.3e} (must be <= 1)")
    assert worst_ratio <= 1

    # check 2: twins, all prefixes
    Zre = 0
    Zim = 0
    truth = 0
    fails = 0
    worst = mp.mpf(0)
    for n in range(2, N + 1):
        z = gmul(P[n], P[n + 2])
        Zre += z[0]
        Zim += z[1]
        truth += 1 if (pr[n] and pr[n + 2]) else 0
        got = round_half(Zre, s8)
        fails += got != truth
        worst = max(worst, abs(mp.mpf(Zre) / s8 - truth))
    print(f"[2] twins: pi_2({N}) = {truth}; rounding failures over all prefixes 2..{N}: {fails}; "
          f"max |Re Z/s^8 - pi_2| = 2^{float(mp.log(worst, 2)):.1f}; "
          f"rigorous bound 66*2^(-2b-7) = 2^{float(mp.log(mp.mpf(66) * mp.mpf(2) ** (-(2 * beta + 7)), 2)):.1f}")
    assert fails == 0

    # check 3: Goldbach, ordered representations r(N') for all N' <= N
    fails = 0
    worst = mp.mpf(0)
    zeros = []
    for Np in range(4, N + 1):
        zre = 0
        for n in range(2, Np - 1):
            a, b = P[n], P[Np - n]
            zre += a[0] * b[0] - a[1] * b[1]
        truth = sum(1 for n in range(2, Np - 1) if pr[n] and pr[Np - n])
        got = round_half(zre, s8)
        fails += got != truth
        worst = max(worst, abs(mp.mpf(zre) / s8 - truth))
        if Np % 2 == 0 and got == 0:
            zeros.append(Np)
    print(f"[3] Goldbach: r(N') exact for all 4<=N'<={N} (even and odd): failures {fails}; "
          f"max error 2^{float(mp.log(worst, 2)):.1f}; even N' with r=0: {zeros}")
    assert fails == 0 and not zeros

    # check 5: consecutive primes at distance exactly g
    for g in (2, 4, 6, 8):
        J = list(range(2, g, 2))
        if N + g + 2 > len(P) - 1:
            P.extend(ind.P(n) for n in range(len(P), N + g + 3))
        kmax = len(J) + 2
        total_num = 0  # numerator over s^(4*kmax)
        for r in range(len(J) + 1):
            from itertools import combinations
            for S in combinations(J, r):
                shifts = [0, g] + list(S)
                acc_re = 0
                for n in range(2, N + 1):
                    z = (1, 0)
                    for h in shifts:
                        z = gmul(z, P[n + h])
                    acc_re += z[0]
                total_num += (-1) ** r * acc_re * s4 ** (kmax - len(shifts))
        got = round_half(total_num, s4 ** kmax)
        prl = sieve(N + g + 8)
        truth = sum(1 for n in range(2, N + 1)
                    if prl[n] and prl[n + g] and not any(prl[n + j] for j in range(1, g)))
        print(f"[5] consecutive primes p<= {N} with next prime p+{g}: got {got}, true {truth} "
              f"({2**len(J)} constellation sums, up to {kmax} indicators)")
        assert got == truth
    return tab


def poly_check(X):
    V = X * X + 1
    beta = V.bit_length() + 1
    tab = Tables(beta)
    ind = Indicator(tab)
    pr = sieve(V + 2)
    s4 = tab.s ** 4
    zre = 0
    truth = 0
    fails = 0
    t0 = time.time()
    for n in range(1, X + 1):
        zre += ind.P(n * n + 1)[0]
        truth += pr[n * n + 1]
        fails += round_half(zre, s4) != truth
    print(f"[4] #{{n<={X}: n^2+1 prime}} = {truth}; beta={beta} M={tab.M}; "
          f"rounding failures over prefixes: {fails}; ({time.time()-t0:.1f}s)")
    assert fails == 0
    # a second polynomial, with two prime conditions: n and n^2+n+41... keep it cheap:
    zre = 0
    truth = 0
    s8 = s4 * s4
    for n in range(2, X + 1):
        a, b = ind.P(n), ind.P(n * n + 1)
        zre += a[0] * b[0] - a[1] * b[1]
        truth += 1 if (pr[n] and pr[n * n + 1]) else 0
    got = round_half(zre, s8)
    print(f"    #{{p<={X}: p and p^2+1 prime}} = {truth}, got {got}  (only p=2 is possible)")
    assert got == truth


def expansion_check(N=3, M=3, p=14, t=12):
    """Check 7: Lemma 7.2 for 8 factors on the doubled system, scaled-down tables.

    The tables are far too coarse to give primes; the identity
        Z = sum_q gamma(q) #(q)
    is algebraic and must hold bit for bit for any tables.
    A query index is q = (bins jM1,jN1,jM2,jN2; branches u1,u2;
                          (l_k, part_k), sigma_k for the 8 kernel slots).
    #(q) = sum over bases v of the bin/branch with sign pattern sigma of
           prod_k kappa_k(v)   (a natural number: the number of solutions of
           the doubled description, by the counting bijection).
    """
    beta = (N + 2).bit_length() + 1
    tab = Tables(beta, M=M, p=p, t=t)
    # direct value: Z = sum_n Pnum(n) Pnum(n+2)
    ind = Indicator(tab)
    Zdirect = (0, 0)
    for n in range(2, N + 1):
        Zdirect = gadd(Zdirect, gmul(ind.P(n), ind.P(n + 2)))

    def copy_data(n):
        """All bases (d,m,x,y) of one copy at n, with their 4 slots."""
        out = []
        for d in range(1, n):
            if n % d:
                continue
            m = n // d
            jM, jN = m.bit_length() - 1, n.bit_length() - 1
            slots = [("L", jM, m, 1 << jM), ("I", jN, n, 1 << jN)]
            for x in units(n):
                for y in units(d):
                    sl = slots + [("E", 0, n + x, n), ("E", 0, d + y, d)]
                    out.append(((jM, jN, int(d == 1)), sl))
        return out

    def slot_terms(kind, j, a, q):
        """For each (l, part): (sigma, kappa >= 0, coefficient as Gaussian int)."""
        R = tab.R(kind, j)
        terms = []
        for l, (U, V) in enumerate(tab.P):
            X = U * q - (a << tab.p)
            Y = V * q
            D = X * X + Y * Y
            sh = q << (tab.t + tab.p)
            eta = 1 if X < 0 else 0
            kre = (sh * abs(X)) // D
            kim = (sh * abs(Y)) // D
            # eps_re(eta) = (-1)^eta ;  eps_im = -i sgn(V)  (-i if V = 0)
            cre = (R[l][0], R[l][1]) if eta == 0 else (-R[l][0], -R[l][1])
            sg = 1 if V > 0 else (-1 if V < 0 else 1)
            cim = gmul(R[l], (0, -sg))
            terms.append(((l, 0), eta, kre, cre))
            terms.append(((l, 1), eta, kim, cim))
        return terms

    counts = {}   # query index -> natural number
    coeff = {}    # query index -> Gaussian integer gamma(q)
    nbases = 0
    for n in range(2, N + 1):
        c1 = copy_data(n)
        c2 = copy_data(n + 2)
        for (bin1, sl1) in c1:
            T1 = [slot_terms(*s) for s in sl1]
            for (bin2, sl2) in c2:
                T2 = [slot_terms(*s) for s in sl2]
                nbases += 1
                for choice in product(*(T1 + T2)):
                    key = (bin1, bin2, tuple((c[0], c[1]) for c in choice))
                    k = 1
                    for c in choice:
                        k *= c[2]
                    if k == 0:
                        continue
                    counts[key] = counts.get(key, 0) + k
                    if key not in coeff:
                        g = (1, 0)
                        for c in choice:
                            g = gmul(g, c[3])
                        coeff[key] = g
    Z = (0, 0)
    for key, cnt in counts.items():
        g = coeff[key]
        Z = gadd(Z, (g[0] * cnt, g[1] * cnt))
    # two minus signs (one per copy) cancel: Z_direct = (+1) * sum gamma #.
    ok = Z == Zdirect
    print(f"[7] 8-factor partitioned expansion, N={N}, M={M}, p={p}, t={t}: "
          f"{nbases} bases, {len(counts)} non-empty query classes; "
          f"sum_q gamma(q)#(q) == direct Z: {ok}")
    assert ok


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    X = int(sys.argv[2]) if len(sys.argv) > 2 else 36
    t0 = time.time()
    exact_identity_check(min(N, 300))
    twin_goldbach_check(N)
    poly_check(X)
    expansion_check()
    print(f"all checks passed in {time.time()-t0:.1f}s")
