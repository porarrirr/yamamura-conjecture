#!/usr/bin/env python3
"""Exact Frobenius two-transitivity and quadratic overlap controls."""
from math import gcd,isqrt,lcm
from flint import nmod_poly

ROWS={
    4:(13,5),5:(7,41),6:(11,13),7:(83,41),8:(11,29),
    9:(43,83),10:(103,17),11:(41,113),12:(29,239),13:(89,23),
    14:(67,47),15:(43,313),16:(23,37),17:(41,89),18:(67,53),
    19:(131,457),20:(269,167)}

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def irr(F,p):
    x=nmod_poly([0,1],p); y=x
    d=F.degree()
    assert d>=2 and F.leading_coefficient()
    for i in range(1,d+1):
        y=y.pow_mod(p,F)
        if i<=d//2 and F.gcd(y-x).degree()!=0:
            return False
    return y==x

def certificates():
    for b,(p,r) in ROWS.items():
        assert prime(p) and prime(r) and min(p,r)>b
        L=lcm(*range(1,b+1))
        a=[L//j for j in range(1,b+1)]
        F=nmod_poly(a,p);B=nmod_poly(a,r)
        assert F.degree()==B.degree()==b-1 and irr(F,p)
        z=[i for i in range(r) if B(i)==0]
        assert len(z)==1
        x=nmod_poly([0,1],r)
        U,S=divmod(B,x-z[0])
        assert not S and irr(U,r)
        assert (2*b)**(b-1)!=b*b*(b-1)**(b-1)
        print(b,"certificate",p,r,z[0])

def pair_gcd(q):
    def mul(u,v):
        a,b=u;c,d=v;z=b*d
        return a*c-48*z,a*d+b*c-6*z
    a,b=(1,0),(0,1)
    e=q
    while e:
        if e&1:a=mul(a,b)
        e//=2
        if e:b=mul(b,b)
    d=gcd(a[0]-(1<<(2*q)),a[1])
    for p in (2,3):
        while d%p==0:d//=p
    return d

def check_gcd():
    for q,p in [(5,11),(113,227),(239,479),(601,6011),(12641,151693)]:
        assert prime(q) and prime(p) and pair_gcd(q)==p
        C=nmod_poly([6,3,2],p);x=nmod_poly([0,1],p)
        assert x.pow_mod(q,C)==1
        assert not q*q//4<p<=q*q//3
    for q in [7,29,41,59,79,83,113,239,601,1009]:
        assert not any(4*p>q*q and 3*p<=q*q and prime(p) and pair_gcd(q)%p==0
                       for p in range(q+1,q*q//3+1,q))

if __name__=="__main__":
    certificates()
    check_gcd()
    print("17 exact modular pairs and 15 quadratic gcd/interval controls")
