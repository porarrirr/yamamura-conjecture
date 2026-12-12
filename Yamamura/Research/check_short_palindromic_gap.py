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


def search_controls():
    total=[0,0]
    for q in (29,41,59,79,83,113,167,229):
        n=q*q
        for d in range(2,min(1000,4*q)+1,2):
            p=n+d
            if d%q==0 or pow(d,q-1,n)!=1 or not isprime(p):
                continue
            f=1;r=d%q
            while r!=1:
                f+=1;r=r*d%q
            if f%2 or f>d:
                continue
            total[0]+=1
            P=pal(d,p);X=nmod_poly([0,1],p)
            G=P.gcd(X.pow_mod(n,P)-1)
            total[1]+=int(G.degree()>0)
    print("bounded additional direct palindromic checks:",total)


if __name__=="__main__":
    trace_controls()
    gap32()
    search_controls()
