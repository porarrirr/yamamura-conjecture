#!/usr/bin/env python3
"""Odd valuations and residual Hasse/dyadic signatures above the degree."""
from math import isqrt,lcm
from flint import nmod_poly


def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))


def char(u,p):
    assert u%p
    return 1 if pow(u,(p-1)//2,p)==1 else -1


def low_contacts(q):
    n=q*q
    assert prime(q)
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    count=0
    for p in range(3,n+1,2):
        if p==q or not prime(p):
            continue
        count+=1
        P=p
        while P*p<=n:P*=p
        b=n//P
        if b==1:
            continue
        X=nmod_poly([0,1],p)
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        J=H.gcd(X.pow_mod(n,H)-1)
        if J(1)==0:J//=X-1
        assert J.degree()==0,(q,p,J)
    print(f"q={q}: no unramified odd contacts below the degree ({count} primes)")


def token(q,p,x,t,reg,unit,signs):
    n=q*q
    assert prime(p) and p>n
    X=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    assert F.gcd(X**n-1)==X-x
    G=(X**n-1)//(X-1)
    assert int((G//(X-x)).resultant(F))==reg
    M=p*p
    z=pow(x,p,M)
    assert pow(z,n,M)==1
    a=v=1
    for j in range(1,n+1):
        v=v*z%M
        a=(a+v*pow(j,-1,M))%M
    assert 0<t<p and a==p*t
    assert n*reg*t%p==unit
    L=lcm(*range(1,n+1))%p
    U=char(reg*L,p)
    V=U*char(1-x,p)
    assert (U,V)==signs
    print(f"q={q}, p={p}: one odd valuation, unit={unit}, Hasse={(U,V)}, mod8={p%8}")
    return p%8,U,V


def primitive_deficit(q,spec):
    X=nmod_poly([0,1],2)
    if q==157:
        r,m,S=154,39,(1,129)
        P=(X**26+X**13+1)//(X*X+X+1)
    else:
        assert q==167
        r,m,S=25,83,(1,)
        P=nmod_poly([1]*83,2)
    assert len({pow(r,j,q) for j in range(m)})==m
    W=[0]*m
    for p,x,e in spec:
        z=pow(x,e,p)
        assert z!=1 and pow(z,q,p)==1
        for j in range(m):
            a=pow(r,j,q)
            for s in S:
                W[j] ^= int(char(1-pow(z,a*s,p),p)<0)
    Z=nmod_poly(W,2)
    assert Z.gcd(P)==1
    print(f"q={q}: the two private primes have full primitive pushdown deficit "
          f"(degree {P.degree()})")


def every_common_twist_167():
    q=167
    def word(p,z):
        return [int(char(1-pow(z,pow(25,j,q),p),p)<0) for j in range(83)]
    U=word(278891,pow(157808,q,278891))
    L=word(4120559,1533413)
    # Common rotation on the upper word; inversion only adds a constant.
    gaps=[sum(U[(j+k)%83]!=L[j] for j in range(83)) for k in range(83)]
    assert (min(gaps),max(gaps),len(set(gaps)))==(33,55,12)
    assert all(0<d<83 for d in gaps)
    print("q=167: all common twists leave a nonzero primitive deficit (weights 33..55)")


if __name__=="__main__":
    low_contacts(157)
    low_contacts(167)
    a=token(157,23066441,7057576,14434447,4962605,19408084,(-1,-1))
    b=token(157,237266251,132975696,52576656,213000502,66836060,(-1,1))
    c=token(167,278891,157808,45711,20394,38137,(1,-1))
    d=token(167,4120559,1533413,879930,333398,2206885,(-1,1))
    primitive_deficit(157,[(23066441,7057576,1),(237266251,132975696,1)])
    primitive_deficit(167,[(278891,157808,167),(4120559,1533413,1)])
    every_common_twist_167()
    for q,A,B,expected in ((157,a,b,(3,1,-1)),(167,c,d,(5,-1,-1))):
        combined=(A[0]*B[0]%8,A[1]*B[1],A[2]*B[2])
        assert combined==expected
        print(f"q={q}: recorded residue and Hasse products {combined}")
