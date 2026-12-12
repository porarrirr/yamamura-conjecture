#!/usr/bin/env python3
"""Exact real and dyadic signatures of relative circular units."""
from flint import fmpz_mod_poly_ctx,nmod_poly
from sympy import primitive_root
from functools import reduce
from operator import xor

CASES=((127,9,9),(151,5,5),(331,11,11),(631,7,7),(641,5,5),
       (673,7,7),(911,5,5),(953,7,4))


def cosets(q,m):
    g=int(primitive_root(q))
    return [[r for k in range(j,q-1,m) if (r:=pow(g,k,q))*2<q]
            for j in range(m)]


def sig(q,classes,a):
    if a==-1:return (1<<len(classes))-1
    assert 1<a<q and a%2==1
    return sum((sum(a*k//q for k in C)%2)<<j for j,C in enumerate(classes))


def rank(masks):
    p={}
    for x in masks:
        while x:
            i=x.bit_length()-1
            if i not in p:
                p[i]=x
                break
            x^=p[i]
    return len(p)


def dyadic_953():
    q,m=953,7
    f=(0,1,4,5,8,9,13,14,15,20,22,26,28,29,30,35,68)
    coefficients=[int(i in f) for i in range(f[-1]+1)]
    R=fmpz_mod_poly_ctx(4)
    F=R(coefficients);x=R([0,1])
    F2=nmod_poly(coefficients,2)
    assert F2.factor()[1]==[(F2,1)]
    assert (2**f[-1]-1)%q==0
    z=pow(x,((2**f[-1]-1)//q)*2*pow(2,-1,q),F)
    assert z!=1 and pow(z,q,F)==1
    powers=[R([1])]
    for _ in range(1,q):powers.append(powers[-1]*z%F)
    C=cosets(q,m)
    inv={}
    for S in C:
        for k in S:
            A=1-powers[k]
            low=nmod_poly([int(c)%2 for c in A.coeffs()],2)
            gcd,bb,_=low.xgcd(F2)
            assert gcd==1
            u=R([int(c) for c in bb.coeffs()])
            inv[k]=u*(2-A*u)%F
            assert inv[k]*A%F==1
    bits={-1:(1<<m)-1}
    for a in (3,5,7,9,11,33):
        d=0
        for j,S in enumerate(C):
            v=R([1])
            for k in S:
                v=(v*powers[-k*((a-1)//2)%q]*(1-powers[a*k%q])*inv[k])%F
            assert v.degree()==0 and int(v[0]) in (1,3)
            d|=((int(v[0])-1)//2)<<j
        bits[a]=d
    P=((3,5,9),(3,7,9,11),(-1,3,7,33))
    assert all(reduce(xor,(sig(q,C,a) for a in row))==0 for row in P)
    positive_masks=[reduce(xor,(bits[a] for a in row)) for row in P]
    assert positive_masks==[46,23,92] and rank(positive_masks)==3
    # The actual Q3 hidden bit t=(η_j+η_{j+[3]}) mod 2.
    CC=[[pow(int(primitive_root(q)),k,q) for k in range(i,q-1,m)] for i in range(m)]
    eta=[sum((powers[k] for k in S),R([])) for S in CC]
    assert all(u.degree()<=0 for u in eta)
    cl=next(i for i,S in enumerate(CC) if 3 in S)
    t=[(int(eta[j][0])+int(eta[(j+cl)%m][0]))%2 for j in range(m)]
    assert t==[0,0,1,1,0,0,0]
    print("q=953 positive unit Kummer basis",P,"mod 4 independent masks",positive_masks,
          "actual dyadic word T=1+4*t",t)


if __name__=="__main__":
    for q,m,d in CASES:
        C=cosets(q,m)
        mask=[sig(q,C,a) for a in [-1]+list(range(3,q,2))]
        assert rank(mask)==d
        print("circular signature rank",q,m,d)
    dyadic_953()
