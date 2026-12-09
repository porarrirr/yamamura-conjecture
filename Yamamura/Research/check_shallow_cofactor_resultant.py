#!/usr/bin/env python3
"""Independent exact cofactor resultants and sparse full-tower coefficient folds."""
from math import gcd,lcm
from collections import defaultdict

from flint import fmpz_poly,nmod_poly
from sympy import n_order


def vp(a,p):
    assert a
    k=0
    while a%p==0:k+=1;a//=p
    return k,a


def exponent(m,p):
    h=0
    while p**(h+1)<=m:h+=1
    return h


def cofactor(m,p):
    L=lcm(*range(1,m+1))
    B=fmpz_poly([0]+[L//k for k in range(1,m+1)])
    G=fmpz_poly([1]*m)
    C=G.resultant(B)
    h=exponent(m,p)
    d,u=vp(C,p)
    identity=vp(B(1),p)[0]-h
    chi=1 if pow(int(u%p),(p-1)//2,p)==1 else -1
    assert gcd(m,p)==1 and d<=h+1 and identity<2
    assert d%2==1 or chi==-1
    lift=nmod_poly([1]*m,p).gcd(nmod_poly([int(c%p) for c in B.coeffs()],p))
    if lift.degree()==1:
        root=-int(lift[0])%p
        order=int(n_order(root,p))
    else:root=order=None
    return h,identity,d,chi,root,order


def fold(m,p,a):
    """Fold p^(h+a)F over Y^m=1 and X^(p^a)=1 independently."""
    h=exponent(m,p);w=p**a;n=m*w
    scale=p**(h+a);mod=p**(h+2)
    step=p**max(0,a-1)
    columns=defaultdict(lambda:[0]*m)
    expected=[0]*m
    for j in range(step,n+1,step):
        u=j;v=scale
        while u%p==0:u//=p;v//=p
        c=v*pow(u,-1,mod)%mod
        columns[j%w][j%m]=(columns[j%w][j%m]+c)%mod
    columns[0][0]=(columns[0][0]+scale)%mod
    for k in range(1,m+1):
        u=k;v=p**h
        while u%p==0:u//=p;v//=p
        e=(w*k)%m
        expected[e]=(expected[e]+v*pow(u,-1,mod))%mod
    identity_coeffs={k:sum(col)%mod for k,col in columns.items()}
    for k,col in columns.items():
        diff=[(c-(expected[i] if k==0 else 0))%mod for i,c in enumerate(col)]
        # Equal coefficients give a multiple of Psi_m(Y).
        assert len(set(diff))==1
    identity_coeffs[0]=(identity_coeffs[0]-sum(expected))%mod
    # In the entire wild identity block the remainder is p^(h+1)
    # times a polynomial whose value at X=1 is zero modulo p.
    # Every p^a-th root reduces to 1, giving strict depth > h+1.
    assert all(c%(p**(h+1))==0 for c in identity_coeffs.values())
    assert sum(identity_coeffs.values())%mod==0


if __name__=="__main__":
    cases=[
        (9,37,(0,0,1,1,26,3)),
        (25,11,(1,-1,1,-1,9,5)),
        (49,23,(1,-1,0,-1,None,None)),
        (225,31,(1,-1,1,1,7,15)),
        (225,61,(1,-1,1,-1,42,15)),
        (289,7,(2,-2,0,-1,None,None)),
    ]
    for m,p,want in cases:
        got=cofactor(m,p)
        assert got==want,(m,p,got)
        for a in (2,4):fold(m,p,a)
        n=m*p*p;M=1<<(n.bit_length()-1)
        print(m,p,got,"first-square Q3:",6*M<=4*n<7*M,flush=True)
