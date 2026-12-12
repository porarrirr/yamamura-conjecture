#!/usr/bin/env python3
"""Exact residue replay (python-flint) of the cyclotomic-unit word."""
from math import isqrt

from flint import nmod_poly


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p)+1))


def chi(a, p):
    b = pow(a % p, (p-1)//2, p)
    assert b in (1, p-1)
    return b != 1


def bit(a, x, p):
    return chi((1-pow(x,a,p))*pow(1-x,-1,p),p)


def actual():
    q,p=7307,102299
    m=(q-1)//2
    assert prime(q) and prime(p) and p==14*q+1 and m==13*281
    n=q*q
    s=1 << (n.bit_length()-1)
    assert 6*s<4*n<7*s
    a,b=82597,64415
    d,rem=divmod(n,p)
    V=nmod_poly([0]+[pow(j,-1,p) for j in range(1,d+1)],p)
    X=nmod_poly([0,1],p)
    assert V.gcd(X.pow_mod(n,V)-1)==(X-a)*(X-b)
    for r, expected in ((a,93088),(b,33108)):
        z=pow(r,p,p*p)
        assert pow(z,q,p*p)==1 and r!=1
        # j divisible by p and j prime to p are kept as separate sums.
        s0=sum(pow(z,p*j,p*p)*pow(j,-1,p*p) for j in range(1,d+1))
        terms=[pow(r,j,p)*pow(j,-1,p)%p for j in range(1,p)]
        geom=(pow(r,d,p)-1)*pow(r-1,-1,p)%p
        unit=(p+s0+p*(geom*sum(terms)+pow(r,d,p)*sum(terms[:rem])))%(p*p)
        assert unit==p*expected
    aa=[pow(4,j,q) for j in range(m)]
    assert len(set(aa))==m and q-1 not in aa
    assert pow(a,1792,p) in (b,pow(b,-1,p)) and aa[3235]==1792
    x=nmod_poly([0,1],2)
    C=nmod_poly([int(chi(1-pow(a,y,p),p)) for y in aa],2)
    T=nmod_poly([int(bit(y,a,p)^bit(y,b,p)) for y in aa],2)
    assert C.gcd(x**m-1)==1
    assert T.gcd(x**m-1)==x+1
    phi,rem=divmod((x**m-1)*(x-1),(x**13-1)*(x**281-1))
    assert not rem and T.gcd(phi)==1 and phi.degree()==3360
    assert not (bit(2,a,p)^bit(2,b,p)) and (bit(3,a,p)^bit(3,b,p))
    print("7307^2: two odd lower contacts, full twist-word rank 3652, primitive rank 3360")


def shifted():
    p=31
    assert bit(2,2,p)^bit(2,4,p)
    assert (1+2)*(1+4)%p==15
    print("PR #695 shift: u_2 gives a nonzero bit at its sole collision 31")


if __name__=="__main__":
    shifted()
    actual()
