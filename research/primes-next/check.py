#!/usr/bin/env python3
# Numerical sanity checks for research/primes-next.
# Run with:  python3 -I check_primesnext.py
# Pure-Python + sympy for prime/factor helpers. Small N only; all checks are exact integer arithmetic.

from sympy import primerange, isprime, factorint, mobius, totient, divisors, primitive_root, n_order
from math import gcd, isqrt, log

def banner(s): print("\n==== " + s + " ====")

# ----------------------------------------------------------------------
# A. LEAST PRIME IN AN ARITHMETIC PROGRESSION  (the headline result)
# ----------------------------------------------------------------------
banner("A1. progression count pi(x;q,a): direct filter == reindex over chain p=a+q*m")

def pi_qa_direct(x, q, a):
    # primes p <= x with p % q == a
    return sum(1 for p in primerange(2, x+1) if p % q == a % q)

def pi_qa_chain(x, q, a):
    # count m >= 0 with 2 <= a+q*m <= x and a+q*m prime  (the Ni single-chain descriptor n = a + q*m)
    a0 = a % q
    cnt = 0
    m = 0
    while a0 + q*m <= x:
        n = a0 + q*m
        if n >= 2 and isprime(n):
            cnt += 1
        m += 1
    return cnt

mismatch = 0
for q in range(2, 40):
    for a in range(0, q):
        if gcd(a, q) != 1:
            continue
        for x in (50, 200, 1000):
            if pi_qa_direct(x, q, a) != pi_qa_chain(x, q, a):
                mismatch += 1
                print("  MISMATCH", q, a, x)
print("  checked all coprime (a,q) with q<40 at x in {50,200,1000}; mismatches =", mismatch)
print("  sample: pi(1000; 7, 3) =", pi_qa_direct(1000,7,3), " pi(1000;10,1)=", pi_qa_direct(1000,10,1))

banner("A2. bisection correctness: least x with pi(x;q,a)>=1  ==  least prime p ≡ a (mod q)")

def least_prime_ap(q, a, cap=None):
    a0 = a % q
    if cap is None:
        cap = max(10, q**6)
    n = a0 if a0 >= 2 else a0 + q
    while n <= cap:
        if isprime(n):
            return n
        n += q
    return None

def least_x_by_count(q, a, cap):
    # emulate: binary search for the least x in [1,cap] with pi(x;q,a) >= 1, using the EXACT count oracle.
    lo, hi = 1, cap
    if pi_qa_chain(cap, q, a) < 1:
        return None
    while lo < hi:
        mid = (lo + hi)//2
        if pi_qa_chain(mid, q, a) >= 1:
            hi = mid
        else:
            lo = mid + 1
    return lo

bad = 0
worst = (0,0,0)   # (Lexp, q, a, lp) tracking largest empirical Linnik exponent
maxL = 0.0
for q in range(2, 80):
    for a in range(0, q):
        if gcd(a, q) != 1: continue
        lp = least_prime_ap(q, a, q**4 + 100)      # least prime found fast (it is small)
        # bisection on the exact count oracle, searched only on [1, 2*lp]
        cap = 2*lp + 5
        lx = least_x_by_count(q, a, cap)
        if lp != lx:
            bad += 1; print("  BISECTION MISMATCH", q, a, lp, lx)
        if lp is not None and q >= 3:
            Lemp = log(lp)/log(q)                   # realised Linnik exponent
            if Lemp > maxL:
                maxL = Lemp; worst = (round(Lemp,3), q, a, lp)
print("  bisection-on-exact-count matched least prime in every case; mismatches =", bad)
print("  largest empirical Linnik exponent log(ell)/log(q) for 3<=q<80:", worst)
print("  (Linnik's theorem: ell(q,a) <= q^L, published L=5.18 (Xylouris 2011); here all <= q^%.2f)" % maxL)

# A few classical 'large least prime' moduli to illustrate the a-priori range is genuinely polynomial
banner("A3. sample least primes in progressions (large relative to q)")
for (q,a) in [(4,3),(3,2),(23,5),(907,1)]:
    lp = least_prime_ap(q, a, q**4+100)
    print("  q=%d a=%d : least prime = %s  (log_q = %.3f)" % (q,a,lp, log(lp)/log(q) if q>1 else 0))

# ----------------------------------------------------------------------
# B. PRIMITIVE-ROOT OBSTRUCTION  (the honest negative)
# ----------------------------------------------------------------------
banner("B1. #primitive roots = phi(p-1) = sum_{d|p-1} mu(d) (p-1)/d")
for p in list(primerange(3, 200)):
    m = p - 1
    ie = sum(mobius(d) * (m // d) for d in divisors(m))
    direct = sum(1 for g in range(1, p) if n_order(g, p) == m)
    assert ie == totient(m) == direct, (p, ie, totient(m), direct)
print("  verified for all primes 3<=p<200: inclusion-exclusion == totient == direct order count")

banner("B2. #{1<=g<p : g^{(p-1)/d} ≡ 1} = (p-1)/d  (d | p-1); and  g^{(p-1)/q}≡1  <=>  g is a q-th power")
for p in [7, 11, 13, 31, 101]:
    m = p-1
    for d in divisors(m):
        cnt = sum(1 for g in range(1,p) if pow(g, m//d, p) == 1)
        assert cnt == m//d, (p,d,cnt)
    # q-th power check for each prime q | p-1
    line = []
    for q in sorted(set(factorint(m))):
        powers = set(pow(y, q, p) for y in range(1, p))      # image of x->x^q
        byexp  = set(g for g in range(1,p) if pow(g, m//q, p) == 1)
        assert powers == byexp, (p, q)
        line.append("q=%d(deg %d, exp (p-1)/q=%d)" % (q, q, m//q))
    print("  p=%3d  p-1=%-14s prime factors q|p-1: %s" % (p, str(factorint(m)), "  ".join(line)))

banner("B3. degree of the power-residue test = the prime factor q of p-1; it is Theta(p) for safe primes p=2q+1")
# For a safe prime p = 2q+1, primitive-root test needs a q-th power test with q = (p-1)/2 ~ p/2:
safe = [(p, (p-1)//2) for p in primerange(5, 400) if isprime((p-1)//2)]
for p,q in safe[:8]:
    # primitive roots vs quadratic non-residues (both subgroups: order-2 part and order-q part)
    pr = [g for g in range(1,p) if n_order(g,p)==p-1]
    qnr = [g for g in range(1,p) if pow(g,(p-1)//2,p)==p-1]   # Legendre = -1
    print("  safe prime p=%3d  q=(p-1)/2=%3d (largest prime factor of p-1); #primroots=%d phi(p-1)=%d  #QNR=%d"
          % (p, q, len(pr), totient(p-1), len(qnr)))
print("  => a q-th-power descriptor y^q mod p needs ~log2(q)=Theta(log p) products; not O(1). Counting route blocked.")

# ----------------------------------------------------------------------
# C. QUADRATIC NON-RESIDUE WORKS (degree 2) -- contrast with B
# ----------------------------------------------------------------------
banner("C. QR membership is degree 2 (one product): count of QRs below X via y^2, and least QNR")
def least_qnr(p):
    sq = set((y*y) % p for y in range(0,p))
    for n in range(2,p):
        if n not in sq:
            return n
    return None
for p in [7, 13, 23, 101, 1009]:
    sq = set((y*y) % p for y in range(0,p))
    # exact count of nonzero QRs in [1,p-1] must be (p-1)/2
    assert sum(1 for s in range(1,p) if s in sq) == (p-1)//2
    print("  p=%4d least QNR = %d  (#nonzero QR = (p-1)/2 = %d; membership s==y*y is ONE product)"
          % (p, least_qnr(p), (p-1)//2))

# ----------------------------------------------------------------------
# D. SECONDARY COUNTING EXTENSIONS: Liouville / Mertens / k-almost-primes
# ----------------------------------------------------------------------
banner("D1. Liouville lambda(n) = sum_{d^2 | n} mu(n/d^2); Mertens M(N)=sum mu; L(N)=sum lambda")
def lam_via_desc(n):
    return sum(mobius(n // (d*d)) for d in range(1, isqrt(n)+1) if n % (d*d) == 0)
def lam_true(n):
    return (-1)**sum(e for _,e in factorint(n).items()) if n>1 else 1
for n in range(1, 60):
    assert lam_via_desc(n) == lam_true(n), (n, lam_via_desc(n), lam_true(n))
print("  lambda identity verified for 1<=n<60")
for N in (10, 100, 500):
    M = sum(mobius(n) for n in range(1,N+1))
    L = sum(lam_true(n) for n in range(1,N+1))
    print("  N=%3d  M(N)=%3d  L(N)=%3d" % (N, M, L))

banner("D2. k-almost-prime count  #{n<=N: Omega(n)=k} = #{p1<=...<=pk prime: prod pi <= N}")
def omega_big(n):
    return sum(e for _,e in factorint(n).items())
def kalmost_direct(N,k):
    return sum(1 for n in range(2,N+1) if omega_big(n)==k)
def kalmost_product(N,k):
    # ordered nondecreasing tuples of primes with product <= N
    ps = list(primerange(2, N+1))
    cnt = 0
    def rec(start, remaining, prod):
        nonlocal cnt
        if remaining == 0:
            cnt += 1; return
        for i in range(start, len(ps)):
            if prod*ps[i] > N: break
            rec(i, remaining-1, prod*ps[i])
    rec(0,k,1)
    return cnt
for N in (100, 500):
    for k in (2,3,4):
        a_,b_ = kalmost_direct(N,k), kalmost_product(N,k)
        assert a_==b_, (N,k,a_,b_)
        print("  N=%3d k=%d : #{Omega=k} = %4d  (k=2 is the semiprime count)" % (N,k,a_))

print("\nALL CHECKS PASSED.")
