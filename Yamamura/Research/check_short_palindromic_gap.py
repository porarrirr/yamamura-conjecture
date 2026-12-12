#!/usr/bin/env python3
"""Exact short reflection, residue-degree gap, and witness controls."""
from flint import nmod_poly
from sympy import cyclotomic_poly, factorint, isprime, primitive_root
from math import prod


def pal(d,p):
    return nmod_poly([1]+[(pow(i,-1,p)+pow(d-i,-1,p))%p for i in range(1,d)]+[1],p)


def harmonic(n,p):
    return nmod_poly([1]+[pow(i,-1,p) for i in range(1,n+1)],p)


def trace_controls():
    count=0
    for p in (11,17,29,41,61,97,151):
        X=nmod_poly([0,1],p)
        for n in range(3,p,2):
            d=p-n
            F=harmonic(n,p);G=harmonic(d-1,p)
            Ft=nmod_poly([0]*(p-n)+list(F)[::-1],p)
            Gt=nmod_poly([0]*(p-(d-1))+list(G)[::-1],p)
            assert F+Ft==G+Gt
            N=X**n-1
            assert (F+Ft)%N==pal(d,p)%N
            # Check the evaluated shortcut on actual split roots, both
            # contacts and units. Compare against direct evaluation.
            g=int(primitive_root(p))
            order=__import__('math').gcd(n,p-1)
            if order>1:
                a=pow(g,(p-1)//order,p)
                assert (int(F(a))+pow(a,d,p)*int(F(pow(a,-1,p))))%p==int(pal(d,p)(a))
            count+=1
    print(count,"exact whole-polynomial trace identities and split-root controls")
    n,p=21,41
    X=nmod_poly([0,1],p)
    Q=X**2+11*X+1
    assert X.pow_mod(n,Q)==1 and Q.factor()[1]==[(Q,1)]
    assert not (harmonic(n,p)%Q) and not (pal(p-n,p)%Q)
    assert X.pow_mod(p,Q)*X%Q==1
    print("actual reciprocal contact control: n=21, p=41, quadratic Q")


def gap32():
    candidates=[]
    for d in range(2,33,2):
        for f in range(2,d+1,2):
            A=int(cyclotomic_poly(f,d))
            fac=factorint(A)
            assert prod(q**e for q,e in fac.items())==A
            assert all(isprime(q) and q<2**64 for q in fac)
            for q,e in fac.items():
                q=int(q)
                if e<2 or q<3 or (q-1)%f or not isprime(q*q+d):
                    continue
                n=q*q;p=n+d
                if any(pow(d,j,q)==1 for j in range(1,f)):
                    continue
                assert pow(d,f,q)==1 and pow(d,f//2,n)==n-1
                X=nmod_poly([0,1],p)
                P=pal(d,p)
                # A contact requires an upper primitive root. Here
                # we test the stronger assertion using every n-th root.
                assert P.gcd(X.pow_mod(n,P)-1).degree()==0
                candidates.append((d,f,q,p))
    assert candidates==[(8,2,3,17),(18,4,5,43),(28,22,23,557)]
    print("Complete fixed-gap exclusion δ≤32; three candidates all fail the short polynomial")


def below_control():
    p,n=11,5**58
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    pe=p
    while pe*p<=n:
        pe*=p
    b=n//pe
    assert b==p-2
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    G=H.gcd(X.pow_mod(n,H)-1)
    assert G==X**2+10*X+5 and G.factor()[1]==[(X+2,1),(X+8,1)]
    c=int(H.leading_coefficient())
    B=H*pow(c,-1,p)
    Q,rem=divmod(X.pow_mod(n,(X-1)*G*B)-1,(X-1)*G)
    assert not rem
    R=int(B.resultant(Q))*pow(c,n-1-G.degree(),p)%p
    assert R==4
    us=[]
    for x in (3,9):
        assert pow(x,5,p)==1 and x!=1
        assert H(pow(x,-1,p))!=0
        assert int(H(pow(x,-1,p)))==(pow(x,-1,p)+pow(x,1-p,p))%p
        m=p*p
        step=pe//p
        z=pow(pow(x,p,m),step,m)
        v=0;u=1
        for j in range(1,n//step+1):
            u=u*z%m
            if j%p:v+=p*pow(j,-1,m)*u
            else:v+=pow(j//p,-1,m)*u
        v=(v+pe)%m
        assert v and v%p==0
        us.append(v//p)
    assert us==[9,10]
    a=R*prod(us)%p
    assert a==8 and pow(a,(p-1)//2,p)==p-1
    print("n=5^58,p=11,b=9: exactly two nonreciprocal contacts, exact unit 8 nonsquare")



def residue_segment_controls():
    from itertools import groupby
    count=0
    for p in (7,17,31,47,97):
        for t in range(1,(p+1)//2):
            for R in range(1,t+1):
                pairs=[]
                for r in range(1,R+1):
                    lo=tuple((j-r)//R for j in range(1,t+1) if (j-r)%R==0)
                    hi=tuple((j-r)//R for j in range(p-t,p) if (j-r)%R==0)
                    assert lo and not set(lo)&set(hi)
                    pairs.append((lo,hi))
                groups=[(sum(1 for _ in rows),len(key[0])+len(key[1]))
                        for key,rows in groupby(pairs)]
                assert len(groups)<=4
                assert sum(L*K for L,K in groups)==2*t
                if R*(R+4)>8*t:
                    assert any(L>=K for L,K in groups)
                count+=1
    print(count,"exact residue-window and four-segment controls")


if __name__=="__main__":
    trace_controls()
    gap32()
    below_control()
    residue_segment_controls()
