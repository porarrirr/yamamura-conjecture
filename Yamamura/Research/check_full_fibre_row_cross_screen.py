#!/usr/bin/env python3
"""Compact exact gcd screen for prime-degree full harmonic fibres."""
from math import gcd
from time import perf_counter
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import primerange, divisors, mobius

X=fmpz_poly([0,1])


def top_power(n,p):
    e=p
    while e*p<=n:
        e*=p
    return e


def lcm_prefix(n):
    L=fmpz(1)
    for p in primerange(2,n+1):
        L*=top_power(n,int(p))
    return L


def cyclo(n):
    pos=fmpz_poly([1])
    neg=fmpz_poly([1])
    for d in divisors(n):
        mu=int(mobius(n//d))
        if mu==1:
            pos*=X**d-1
        elif mu==-1:
            neg*=X**d-1
    a,b=divmod(pos,neg)
    assert not b
    return a


def row(n, ell, d):
    m=n//ell
    L=lcm_prefix(m)
    A=[fmpz(0)]*d
    A[0]=ell*L
    for j in range(1,m+1):
        A[j%d]+=L//j
    return fmpz_poly(A)


def lower(n,q):
    L=lcm_prefix(n)
    A=[fmpz(0)]*q
    A[0]=L
    for j in range(1,n+1):
        A[j%q]+=L//j
    return fmpz_poly([1]*q).resultant(fmpz_poly(A))


def audit(n,q,packets):
    t=perf_counter()
    W=lower(n,q)
    print(n,q,"lower bits",W.bit_length(),"time",round(perf_counter()-t,3),flush=True)
    gcds=[]
    for ell,d in packets:
        t=perf_counter()
        C=cyclo(d).resultant(row(n,ell,d))
        g=gcd(W,C)
        gcds.append(g)
        print(n,ell,d,"row bits",C.bit_length(),"gcd",
              g if g.bit_length()<1000 else f"{g.bit_length()} bits",
              "time",round(perf_counter()-t,3),flush=True)
    return W,gcds


def small_exception(q,p,x,expected):
    n=q*q
    assert p*p>n and p%q==1 and p<=n
    inv=[0]+[pow(i,-1,p) for i in range(1,n//p+1)]
    H=nmod_poly(inv,p)
    Xp=nmod_poly([0,1],p)
    assert nmod_poly([1]*n,p).gcd(H)==Xp-x
    mod=p*p
    z=pow(x,p,mod)
    assert z%p==x and pow(z,q,mod)==1
    digit=p
    term=1
    for i in range(1,n+1):
        term=term*z%mod
        c=pow(i//p,-1,mod) if i%p==0 else p*pow(i,-1,p)
        digit=(digit+c*term)%mod
    assert digit==p*expected
    print("small exception",n,p,x,"valuation one; divided digit",expected,flush=True)


if __name__=="__main__":
    import sys
    if sys.argv[1:]==["--anchor"]:
        W,gs=audit(237**2,79,((79,79),(79,237),(79,711),(3,237)))
        assert W.bit_length()==6318863 and gs==[1,1,1,1]
    else:
        for q,g in ((5,1),(7,1),(29,1),(41,83),(59,1),(83,167)):
            _,gs=audit(q*q,q,((q,q),))
            assert gs==[g]
        small_exception(41,83,70,15)
        small_exception(83,167,147,55)
