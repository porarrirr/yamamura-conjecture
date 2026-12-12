#!/usr/bin/env python3
"""Relative norm character words for mixed translated Hilbert pairings."""
from hashlib import sha256
from math import gcd, lcm, prod
from flint import fmpz_mat, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def bit(u, p):
    u %= p
    assert u
    return int(pow(u, (p-1)//2, p)==p-1)


def quintic_shift():
    n,q,p=25,5,31
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    G=fmpz_poly([1]*n)
    X=fmpz_poly([0,1])
    cols=[]
    cur=-A%G
    for _ in range(n-1):
        cols.append([cur[i] for i in range(n-1)])
        cur=cur*X%G
    D=fmpz_mat(list(map(list,zip(*cols)))).charpoly()
    disc=abs(int(D.resultant(D.derivative())))
    assert disc and gcd(int(D[0]),int(D[1]))==p
    while disc%p==0:
        disc//=p
    T=lcm(disc,8,q)
    c=T*((4*p*L)*pow(T,-1,p*p)%(p*p))
    assert c%(8*q)==0 and (c-4*p*L)%(p*p)==0
    # Same exact collision-support argument as #695: outside the pencil
    # discriminant no collision, and at every other odd prime the original
    # polynomial is unchanged mod that prime.
    x=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    S=nmod_poly([1]*n,p)
    H=(x-2)*(x-4)
    assert S.gcd(F)==H
    assert int((S//H).resultant(F))==1
    roots=(2,4,8,16)
    lowers={y:int(F(y)) for y in roots}
    for y in (2,4):
        z=pow(y,p,p*p)
        v=(1+sum(pow(z,j,p*p)*pow(j,-1,p*p)
                 for j in range(1,n+1))+4*p)%(p*p)
        assert v%p==0 and v
        lowers[y]=v//p
    assert (lowers[2],lowers[4])==(14,10)
    assert bit(14*10,p)==0 and bit(-14*10,p)==1 and bit(-14*10*int(H(1)),p)==0
    assert int(D(c))%p**3==p*p*(L**24*14*10%p)
    # Upper is unit at every place. On the lower packet all self-pairings vanish.
    for a in range(1,q):
        ai=pow(a,-1,q)
        odd={2,4}
        common=sum(pow(y,a,p) in odd for y in odd)
        selfbit=bit((-1)**common*prod(lowers[pow(y,j,p)] for y in odd for j in (a,ai)),p)
        assert selfbit==0
    norms=[int((x**q-y).resultant(F)) for y in roots]
    assert norms==[12,16,27,23]
    u=[bit(v,p) for v in norms]
    assert u==[1,0,1,1]
    mixed=[u[j]^u[(j+1)%4] for j in range(4)]
    g=nmod_poly([1,0,0,0,1],2)
    assert g.gcd(nmod_poly(u,2)).degree()==0 and mixed==[1,1,0,0]
    print("exact #695 shift: both self families pass, mixed bits",mixed,flush=True)


def long_word():
    q,p=7307,102299
    n=q*q
    M=1<<(n.bit_length()-1)
    assert isprime(q) and isprime(p) and p==14*q+1 and 6*M<4*n<7*M
    b=n//p
    x=nmod_poly([0,1],p)
    K=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
    H=(x-82597)*(x-64415)
    assert K.gcd(x.pow_mod(n,K)-1)==H and K.degree()==520
    R=x.pow_mod(q,K)
    scale=pow(int(K.leading_coefficient()),q-R.degree(),p)
    gen=int(primitive_root(q))
    a=82597
    assert pow(a,q,p)==1 and a!=1
    e=1
    u=[]
    j0=None
    for j in range(q-1):
        y=pow(a,e,p)
        if y==64415:
            j0=j
        fast=int(K.resultant(R-y))*scale*y%p
        if j<8:
            assert int((x**q-y).resultant(x*K))==fast
        u.append(bit(fast,p))
        e=e*gen%q
    assert j0==2817 and sum(u)==3655
    assert sha256(bytes(u)).hexdigest()=="f43c60d1bac0288fd7e5ba877bdd96c4aa27b00ca640a533037ba78c3b34ed05"
    t=nmod_poly([0,1],2)
    G=t**(q-1)-1
    U=nmod_poly(u,2)
    assert U.gcd(G).degree()==0
    mixed=(U*(1+t**(q-1-j0)))%G
    P=(1+t**((q-1)//2))*(1+t**((q-1)//13))*(1+t**((q-1)//281))%G
    pm=P*mixed%G
    rank=(q-1)-G.gcd(pm).degree()
    assert rank==3360 and sum(int(v) for v in pm.coeffs())==3724
    print("actual 7307² split lower word: all 7306 coordinates recoverable;",
          "projected mixed rank",rank,"nonzero coordinates",3724,flush=True)


if __name__=="__main__":
    quintic_shift()
    long_word()
