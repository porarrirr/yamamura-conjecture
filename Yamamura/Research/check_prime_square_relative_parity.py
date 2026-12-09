"""Finite checks of the parity arithmetic, not evidence of universal nonsquareness."""
from itertools import product
from math import gcd, lcm
import sympy as sp


def indices(lower, fibers):
    assert len(lower) == len(fibers) and all(x >= 0 for x in lower)
    assert all(y >= 0 for row in fibers for y in row)
    upper = [y for row in fibers for y in row]
    rel = [sum(row) for row in fibers]
    a = sum(x % 2 for x in lower)
    b = sum(y % 2 for y in upper)
    c = sum(y % 2 for y in rel)
    m = len(lower)
    matches = [sum((lower[(i+s)%m]%2)*(rel[i]%2) for i in range(m)) for s in range(m)]
    raw = [sum(min(lower[(i+s)%m],rel[i]) for i in range(m)) for s in range(m)]
    w, w0 = sum(matches), a*b
    h0 = sum(min(x,y) for x in lower for y in upper)
    assert w == a*c and w <= w0 <= h0
    assert (w0-w)%2 == 0 and w <= sum(raw)
    u, v = sum(lower), sum(upper)
    assert w%2 == (u%2)*(v%2)
    assert ((u+w)%2)*((v+w)%2) == 0
    assert ((u+w)%2 + (v+w)%2) == (u+v)%2
    return w,w0,h0


def actual_split(q,p):
    n=q*q
    assert p>n and (p-1)%n==0 and sp.isprime(p)
    z=pow(int(sp.primitive_root(p)),(p-1)//n,p)
    coeff=[1]+[pow(i,-1,p) for i in range(1,n+1)]
    def val(k):
        x=pow(z,k%n,p); a=0
        for c in reversed(coeff): a=(a*x+c)%p
        return a
    m=(q-1)//2
    low=[val(q*k)*val(-q*k)%p for k in range(1,m+1)]
    fibers=[[] for _ in range(m)]
    for k in range(1,(n+1)//2):
        if k%q:
            i=min(k%q,q-k%q)-1
            fibers[i].append(val(k)*val(-k)%p)
    assert all(len(row)==q for row in fibers)
    # Every control has one whole layer of units, so its true cross
    # valuations are zero, regardless of unknown positive depths in the other.
    assert all(low) or all(y for row in fibers for y in row)
    assert indices([int(x==0) for x in low],[[int(y==0) for y in row] for row in fibers])==(0,0,0)


def main():
    count=0
    for vals in product(range(4),repeat=8):
        indices(vals[:2],[vals[2:5],vals[5:8]])
        count+=1
    # Strict fiber loss: two extra odd upper valuations disappear in a relative norm.
    assert indices([1],[[1,1,1]])[:2]==(1,3)
    # Nontrivial residue degree f=3: embedding arrays repeat each orbit f times.
    assert indices([1]*3+ [2]*3,[[1,1,1]]*3+[[0,0,0]]*3)[:2]==(9,27)
    x=sp.Symbol('x')
    for q in (3,5,7,11,13):
        n=q*q; L=lcm(*range(1,n+1))
        a=sp.Poly.from_list([L//i for i in range(n,0,-1)]+[L],x)
        u=int(a.resultant(sp.Poly(sp.cyclotomic_poly(q,x),x)))
        v=int(a.resultant(sp.Poly(sp.cyclotomic_poly(n,x),x)))
        assert u>0 and v>0 and gcd(u,v)==1
    for q,p in [(5,601),(7,491),(29,10093),(29,33641)]: actual_split(q,p)
    print(f'PASS {count} parity arrays, 2 strict synthetic controls, 5 exact norm pairs, 4 actual split rows; SymPy {sp.__version__}')


if __name__=='__main__': main()
