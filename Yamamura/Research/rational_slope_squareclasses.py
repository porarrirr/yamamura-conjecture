#!/usr/bin/env python3
"""Exact checks for rational-slope second-band shifted square towers."""
import math
from itertools import combinations
from sympy import isprime
from sympy.polys.galoistools import gf_rem
from sympy.polys.domains import ZZ

def constant(c):
    return (2**(c*c)+1)//3

def tower(p,e,c):
    return (3*(p**e-1)//2+c)**2

def resultant_mod(f,g,p):
    # Descending coefficients; Euclidean resultant recursion.
    out=1
    while len(g)>1:
        m,n=len(f)-1,len(g)-1
        r=gf_rem(f,g,p,ZZ)
        if not r: return 0
        if m*n%2: out=-out
        out=out*pow(int(g[0]),m-(len(r)-1),p)%p
        f,g=g,r
    return int(out*pow(int(g[0]),len(f)-1,p)%p) if g else 0

def direct(n,p):
    q=1
    while q*p<=n: q*=p
    # Build full normalized polynomial directly from rational coefficients.
    coeff=[0]*(n+1)
    coeff[0]=q%p
    for k in range(1,n+1):
        u=k; a=1
        while u%p==0: u//=p; a*=p
        coeff[k]=(q//a)*pow(u,-1,p)%p
    while coeff and not coeff[-1]: coeff.pop()
    return resultant_mod([1]*n,coeff[::-1],p)

def run():
    cs=[3,5,7,11,13,17,19,23,29]
    constants=[constant(c) for c in cs]
    assert all(a%8==3 for a in constants)
    assert all(math.gcd(a,b)==1 for a,b in combinations(constants,2))
    primes=[p for p in range(5,2000,2) if isprime(p)]
    checks=witnesses=0
    for p in primes:
        for e in (2,4,6):
            for c,a in zip(cs,constants):
                n=tower(p,e,c); q=p**(2*e)
                if not 2*q<=n<3*q: continue
                assert n%4==1 and n%(p-1)==c*c%(p-1)
                def geom(k):
                    if k==0:return (1,0)
                    u,v=geom(k//2); u,v=u*u%p,v*(1+u)%p
                    return ((-2*u)%p,(v+u)%p) if k%2 else (u,v)
                assert geom(n)[1]==a%p
                checks+=1
                witnesses+=pow(a%p,(p-1)//2,p)==p-1
    direct_checks=0
    for p,e,cs0 in [(5,2,[1,3,5,7]),(7,2,[1,3,5,7]),(11,1,[1,2])]:
        for c in cs0:
            n=tower(p,e,c); q=p**(2*e)
            if e%2 or not 2*q<=n<3*q:continue
            expected=constant(c)*pow(pow(2,-1,p),n-1,p)%p
            actual=direct(n,p)
            assert actual==expected,(p,e,c,n,actual,expected)
            direct_checks+=1
    print(f'constants={len(cs)} pairwise_gcd={len(cs)*(len(cs)-1)//2} band_checks={checks} nonsquare={witnesses} direct_resultants={direct_checks}')
    for p in (7,11,19,31,41,47):
        for c,a in zip(cs,constants):
            if pow(a%p,(p-1)//2,p)!=p-1:continue
            for e in range(2,22,2):
                n=tower(p,e,c); q=p**(2*e); Q=1<<(n.bit_length()-1)
                if 2*q<=n<3*q and 3*Q<=2*n and 4*n<7*Q:
                    print('hard quarter:',p,c,e,n);break
            break
if __name__=='__main__':run()
