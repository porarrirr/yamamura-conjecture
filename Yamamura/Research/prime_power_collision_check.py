from sympy import primerange, factorint, isprime, n_order
from sympy.polys.galoistools import gf_gcd
from sympy.polys.domains import ZZ
from sys import version
pairs=[(9,3137311,1876685),(81,1783,976),(729,2917,2669),(25,751,80),(169,92951,3289),(1849,3206167,2611508)]
def evaluate(c,x,p):
    v=0
    for a in reversed(c): v=(v*x+a)%p
    return v
for n,p,r in pairs:
    q=next(iter(factorint(n))); d=n//q
    assert isprime(p) and (p-1)%n==0 and pow(r,d,p)==1 and r!=1
    c=[1]+[pow(k,-1,p) for k in range(1,n+1)]
    phi=[int(j%d==0) for j in range(n-d,-1,-1)]
    assert len(gf_gcd(c[::-1],phi,p,ZZ))==1
    g=[1]*d
    gcd=gf_gcd(c[::-1],g,p,ZZ)
    assert gcd==[1,(-r)%p],gcd
    v=evaluate([1]+[pow(k,-1,p*p) for k in range(1,n+1)],r,p*p)
    assert v%p==0 and v//p!=0
    print(n,p,r,'lower normalized residue',v//p)
count=0
for q,a in [(3,2),(3,4),(5,2),(7,2),(11,2),(13,2)]:
    n=q**a; d=n//q
    phi=[int(j%d==0) for j in range(n-d,-1,-1)]
    for p in primerange(n+1,1200):
        f=int(n_order(p%q,q))
        if pow(p,f,q**(a//2+1))==1: continue
        c=[1]+[pow(k,-1,p) for k in range(1,n+1)]
        assert len(gf_gcd(c[::-1],phi,p,ZZ))==1,(n,p)
        count+=1
assert count==888
print('excluded-support independent gcd checks:',count)
print(version)
