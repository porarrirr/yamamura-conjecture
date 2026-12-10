from math import lcm
from sympy import Poly, cyclotomic_poly, divisors, symbols
x = symbols("x")
def factors(n):
    L = lcm(*range(1,n+1))
    A = Poly.from_list([L//j for j in range(n,0,-1)]+[L], x)
    return {int(d):abs(int(cyclotomic_poly(d,x,polys=True).resultant(A))) for d in divisors(n) if d>1}
def unit(v,q):
    assert v
    while v % q == 0:
        v //= q
    return v
def prodmod(factors,M):
    t=1
    for v in factors:
        t=t*(v%M)%M
    return t
for n in [9,15,21,45,49,75,147]:
    R=factors(n)
    for q in [2,3,5,7]:
        for b in [1,2,3]:
            M=q**b
            full=prodmod((unit(v,q) for v in R.values()),M)
            low=prodmod((unit(v,q) for d,v in R.items() if d%M),M)
            assert full==low
            if n==147 and q==7 and b in [2,3]:
                assert unit(R[147],7)%M==(1 if b==2 else 246)
                print(n,q,b,'full',full,'layers',[(d,unit(v,q)%M) for d,v in R.items()],flush=True)
    print('PASS',n,'all',len(R),'nontrivial conductors, 12 projections',flush=True)
