#!/usr/bin/env python3
"""Exact mod-p checks for the Euler/Hermite cyclotomic obstruction."""
from math import comb, prod
from functools import lru_cache
import sympy as sp
x = sp.Symbol('x')

@lru_cache(None)
def cyclo(d):
    return sp.Poly(sp.cyclotomic_poly(d, x), x)

def poly(coeff, p):
    return sp.Poly.from_list(list(reversed(coeff)), x, modulus=p)

def check(n, p, L, d, constant=1):
    assert n % d == 0 and d % L == 0 and p > n and d > L
    M = n // L
    # D_r = Y*C_r, with D_L constant term equal to the original F_n constant.
    blocks = [poly([constant if r == L else 0] +
                   [pow(L*h+r, -1, p) for h in range(M)], p)
              for r in range(1, L+1)]
    coeff = [(-1)**(L-1)*constant] + [
        prod(range(1,L))*pow(prod(range(L*h+1,L*h+L+1)), -1, p)
        for h in range(M)]
    P = poly(coeff, p)
    assert P == sum(((-1)**(r-1)*comb(L-1,r-1)*blocks[r-1]
                     for r in range(1,L+1)), poly([0],p))
    phi = cyclo(d//L).set_modulus(p)
    g = phi
    for B in blocks:
        g = g.gcd(B)
    h = phi
    Q = P
    for k in range(L+1):
        h = h.gcd(Q)
        Q = Q.diff()
    assert g == h, (n,p,L,d,constant,g,h)
    assert h.gcd(Q).degree() == 0, (n,p,L,d,constant)
    f = sp.n_order(p,d//L)
    if sp.n_order(p,d) == L*f:
        F = poly([constant]+[pow(k,-1,p) for k in range(1,n+1)],p)
        direct = cyclo(d).set_modulus(p).gcd(F)
        assert direct.degree() == L*g.degree(), (n,p,L,d,constant)
        if direct.degree():
            assert (L+1)*f <= M
        return True, g.degree()>0
    return False, g.degree()>0

def check_small_band(m,p,L,d):
    assert m<p and d%L==0 and d>L and sp.gcd(d,p)==1
    f=sp.n_order(p,d//L)
    assert sp.n_order(p,d)==L*f
    M,R=divmod(m,L)
    phi=cyclo(d//L).set_modulus(p)
    H=poly([0]+[pow(k,-1,p) for k in range(1,m+1)],p)
    direct=cyclo(d).set_modulus(p).gcd(H)
    g=phi
    for lo,hi,N in ((1,R,M+1),(R+1,L,M)):
        K=hi-lo+1
        if K<=0: continue
        blocks=[poly([pow(L*h+r,-1,p) for h in range(N)] or [0],p)
                for r in range(lo,hi+1)]
        for B in blocks: g=g.gcd(B)
        P=poly([prod(range(1,K))*pow(prod(range(L*h+lo,L*h+hi+1)), -1,p)
                for h in range(N)] or [0],p)
        assert P==sum(((-1)**j*comb(K-1,j)*B for j,B in enumerate(blocks)),poly([0],p))
        if N:
            h=phi; Q=P
            for j in range(K): h=h.gcd(Q); Q=Q.diff()
            gg=phi
            for B in blocks: gg=gg.gcd(B)
            assert h==gg
            if direct.degree(): assert K*f<=N-1
    assert direct.degree()==L*g.degree()
    if direct.degree():
        assert M>=1 and (L-R)*f<=M-1
        if R: assert R*f<=M
        assert L*L*f<2*m
    return direct.degree()>0

def small_tests():
    checks=hits=0
    for p in sp.primerange(5,42):
        for d in range(3,41):
            if d%p==0: continue
            for L in sp.divisors(d):
                if L==d or sp.n_order(p,d)!=L*sp.n_order(p,d//L): continue
                for m in sorted({1,2,int(p)-1,int(p)//2,min(int(p)-1,d),min(int(p)-1,L+1)}):
                    hits+=check_small_band(m,int(p),L,d); checks+=1
    print(f'{checks} small-band direct gcd and grouped multiplicity comparisons; {hits} hits')

def main():
    count = tower = hits = tower_hits = nontrivial = 0
    for n in range(3,41):
        for p in list(sp.primerange(n+1, 2*n+50))[:3]:
            for d in sp.divisors(n):
                for L in sp.divisors(d):
                    if L==d: continue
                    t,h=check(n,p,L,d)
                    count+=1; tower+=t; hits+=h; tower_hits+=t and h
                    nontrivial+=L>1 and h
    # Nontrivial positive common-root control (constant changed from 1).
    t,h=check(6,31,2,6,19*pow(12,-1,31)%31)
    assert h
    examples=[]
    for n in (45,225,441,1089,2025):
        for p in sp.primerange(n+1, n+250):
            for L in sp.divisors(n):
                if L<=1 or L==n: continue
                f=sp.n_order(p,n//L)
                if sp.n_order(p,n)==L*f and L*L<n and 2*f<=n//L and (L+1)*f>n//L and f%2:
                    t,h=check(n,p,L,n)
                    assert t and not h
                    examples.append((n,p,L,int(f)))
                    break
            if examples and examples[-1][0]==n: break
    assert examples
    print(f'{count} block/multiplicity comparisons; {tower} direct cyclotomic checks; {hits} common-root hits, {tower_hits} tower hits; {nontrivial} hits with L>1; positive control passed')
    print('Strict exclusions with odd residue degree and old bounds satisfied:',examples)

if __name__=='__main__': main(); small_tests()
