"""Independent arithmetic replay; actual harmonic cyclotomic norms."""
from math import gcd, lcm, prod, isqrt
from itertools import combinations
from random import Random
import sympy as sp

def gcd_free(values):
    t = len(values)
    atoms = [(v, tuple(int(i == j) for i in range(t))) for j, v in enumerate(values) if v > 1]
    while True:
        pair = next(((i, j, gcd(atoms[i][0], atoms[j][0])) for i,j in combinations(range(len(atoms)),2) if gcd(atoms[i][0],atoms[j][0])>1),None)
        if pair is None: return atoms
        i,j,g = pair
        a,u=atoms[i]; b,v=atoms[j]
        atoms=[z for k,z in enumerate(atoms) if k not in (i,j)]
        atoms.extend((c,w) for c,w in [(a//g,u),(b//g,v),(g,tuple(x+y for x,y in zip(u,v)))] if c>1)

def strip(v,B):
    for p in sp.primerange(B+1):
        while v%p==0: v//=p
    return v

def jacobi(a,b):
    assert b>0 and b%2
    a%=b; s=1
    while a:
        while not a%2:
            a//=2
            if b%8 in (3,5): s=-s
        a,b=b,a
        if a%4==b%4==3:s=-s
        a%=b
    return s if b==1 else 0

def bareiss(M):
    a=[r[:] for r in M]; n=len(a); prev=1; sign=1
    for k in range(n-1):
        if a[k][k]==0:
            i=next((i for i in range(k+1,n) if a[i][k]),None)
            if i is None:return 0
            a[i],a[k]=a[k],a[i];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=a[i][j]*pivot-a[i][k]*a[k][j]
                assert z%prev==0
                a[i][j]=z//prev
        for i in range(k+1,n):a[i][k]=0
        prev=pivot
    return sign*a[-1][-1]

def norm_values(n):
    x=sp.Symbol('x'); L=lcm(*range(1,n+1)); A=sp.Poly(L+sum(L//j*x**j for j in range(1,n+1)),x)
    ds=sp.divisors(n)[1:]; R=[]
    for d in ds:
        phi=sp.Poly(sp.cyclotomic_poly(d,x),x); k=phi.degree(); cols=[]
        for j in range(k):
            r=(A*sp.Poly(x**j,x)).rem(phi); cols.append([int(r.nth(i)) for i in range(k)])
        v=bareiss([list(row) for row in zip(*cols)])
        assert v==int(sp.resultant(phi,A)) and v>0 and v%2
        R.append(v)
    return ds,R

def verify(values,B):
    atoms=gcd_free(values); bs=[b for b,e in atoms]
    assert all(gcd(a,b)==1 for a,b in combinations(bs,2))
    assert all(prod(b**e[i] for b,e in atoms)==v for i,v in enumerate(values))
    active=[i for i,(b,e) in enumerate(atoms) if sum(e)%2]
    marked={i for i in active if any(j!=i and (jacobi(bs[i],bs[j])==-1 or jacobi(bs[j],bs[i])==-1) for j in range(len(bs)))}
    small={i for i in active if any(jacobi(bs[i],p)==-1 for p in sp.primerange(3,B+1))}
    assert all(isqrt(bs[i])**2!=bs[i] for i in marked|small)
    assert (isqrt(prod(values))**2==prod(values))==all(isqrt(bs[i])**2==bs[i] for i in active)
    return atoms,active,marked,small

if __name__=='__main__':
    rng=Random(20261209)
    for _ in range(500):
        values=[prod(p**rng.randrange(4) for p in [3,5,7,11,13]) for _ in range(rng.randrange(2,7))]
        atoms,active,marked,small=verify(values,2)
        count=sum(e%2 for e in sp.factorint(prod(values)).values())
        assert len(marked|small)<=count
        for a,b in combinations([b for b,e in atoms],2):assert jacobi(a,b)==sp.jacobi_symbol(a,b)
    for n,B in [(9,9),(25,25),(49,49),(81,81),(25,2)]:
        ds,R=norm_values(n); values=[strip(r,B) for r in R]
        atoms,active,marked,small=verify(values,B)
        print(f'n={n}, B={B}, d={ds}, active={len(active)}, reciprocal={len(marked)}, small={len(small)}, union={len(marked|small)}',flush=True)
        if (n,B)==(9,9): assert len(marked)==2 and len(small)==0 and all(gcd(a,b)==1 for a,b in combinations(values,2))
        if (n,B)==(25,25): assert len(marked)==2
    print('PASS: 500 factored arithmetic controls; 10 distinct actual integer norm determinants (12 replayed).')
