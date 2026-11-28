# Independent check by the coordinating session; shares no code with tools/mcq.
import itertools
n=6
def targets(x):
    x0,x1,x2,x3,x4,x5=x
    return (x0&x1 ^ x2&x3, x0&x4 ^ x2&x5, x0&x4 ^ x0&x5 ^ x2&x4, x0&x2 ^ x1&x4 ^ x3&x5)
def circuit(x):
    x0,x1,x2,x3,x4,x5=x
    g0=x0&(x2^x4); g1=(x0^x2)&(x0^x4^x5); g2=x2&(x0^x5)
    g3=(x3^x4^g0^g1)&(x1^g0^g2)
    g4=(x0^x3^g0^g1)&(x1^x2^x5^g0^g2)
    g5=(x0^x3^x4^g0^g1)&(x1^x2^g0^g2)
    return (g0^g2^g3^g5, g0^g2, x0^g1^g2, x0^g1^g4^g5)
ok=all(targets(x)==circuit(x) for x in itertools.product((0,1),repeat=6))
print("6-AND circuit correct on all 64 inputs:", ok)
# quadratic complexity: forms modulo affine = alternating forms, 15 coordinates (i<j)
pairs=[(i,j) for i in range(n) for j in range(i+1,n)]; idx={p:k for k,p in enumerate(pairs)}
def form(terms): 
    v=0
    for i,j in terms: v^=1<<idx[(min(i,j),max(i,j))]
    return v
T=[form([(0,1),(2,3)]),form([(0,4),(2,5)]),form([(0,4),(0,5),(2,4)]),form([(0,2),(1,4),(3,5)])]
def wedge(a,b):
    v=0
    for (i,j),k in idx.items():
        if ((a>>i)&1)*((b>>j)&1) ^ ((a>>j)&1)*((b>>i)&1): v|=1<<k
    return v
R=sorted({wedge(a,b) for a in range(1,64) for b in range(1,64)}-{0})
Rset=set(R); print("rank-2 alternating forms:",len(R))
def rank(vs):
    basis=[]
    for v in vs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def spanset(gens):
    S={0}
    for g in gens: S|={s^g for s in S}
    return S
assert rank(T)==4
found=False; seen=set()
for a,b in itertools.combinations_with_replacement(R,2):
    U=frozenset(spanset(T+[a,b]))
    if U in seen: continue
    seen.add(U)
    r2=[u for u in U if u in Rset]
    dimU=len(U).bit_length()-1
    if rank(r2)==dimU: found=True; print("spanned:",dimU,a,b); break
print("distinct spaces T+<r1,r2> checked:",len(seen))
print("some space of dimension <= 6 containing T is spanned by rank-2 forms:",found, "=> MC_q <= 6" if found else "=> MC_q >= 7")
# also T itself
print("rank-2 forms inside T:",[t for t in spanset(T) if t in Rset])
