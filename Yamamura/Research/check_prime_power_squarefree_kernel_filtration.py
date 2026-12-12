#!/usr/bin/env python3
"""Exact depth-one certificates at primes lifting beyond q²."""
from flint import nmod_poly
from math import isqrt


def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))


def valuation(n,q):
    r=0
    while n%q==0:
        n//=q
        r+=1
    return r


def anchor(q,e,p,t,expected_b,expected_r,expected_j,expected_u):
    assert prime(q) and prime(p)
    n=q**(2*e)
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    h=q-1
    while h%2==0:
        h//=2
    assert valuation(p**h-1,q)==t and 2<=t<e
    J=e+t-1
    assert e<=J<2*e
    pe=p
    while pe*p<=n:
        pe*=p
    b=n//pe
    assert b==expected_b and pe>=p*p
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    # Work with the prefix only; full support is excluded above the cut.
    G=H.gcd(X.pow_mod(q**J,H)-1)
    if G(1)==0:
        G=G//(X-1)
    assert G==X-expected_r
    assert pow(expected_r,q**expected_j,p)==1
    assert pow(expected_r,q**(expected_j-1),p)!=1
    m=p*p
    z=pow(expected_r,p,m)
    assert z%p==expected_r and pow(z,q**expected_j,m)==1
    step=pe//p
    z=pow(z,step,m)
    u=0
    power=1
    for i in range(1,n//step+1):
        power=power*z%m
        if i%p:
            u=(u+p*pow(i,-1,m)*power)%m
        else:
            u=(u+pow(i//p,-1,m)*power)%m
    assert (u+pe)%m==p*expected_u
    # Recurrence: every possible q-power order in the leading polynomial
    # is already within q^(2e) at the chosen exponent.
    assert all(pow(p,d,q**(2*e+1))!=1 for d in range(1,b+1))
    print(f"q={q}, E={2*e}, p={p}, t={t}, J={J}, b={b}, r={expected_r}, order=q^{expected_j}, depth unit={expected_u}")


if __name__=="__main__":
    anchor(3,10,379,3,64,271,3,71)
    anchor(3,16,19,2,15,11,1,12)
    anchor(3,22,163,4,12,41,4,136)
    anchor(5,9,151,2,48,148,2,83)
    anchor(5,12,101,2,5,87,1,39)
    anchor(7,6,197,2,9,40,2,172)
    anchor(11,5,1453,2,8,1367,1,1366)
