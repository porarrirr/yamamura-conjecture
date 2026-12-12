#!/usr/bin/env python3
"""Cauchy degree-drop, direct upper factors, and safe-prime controls."""
from math import isqrt
from flint import nmod_poly


def prime(p):
    return p > 1 and all(p%j for j in range(2,isqrt(p)+1))


def order(p,d):
    x=p%d
    k=1
    while x!=1:
        x=x*p%d
        k+=1
    return k


def psum(p,s,w):
    x=nmod_poly([0,1],p)
    out=nmod_poly([],p)
    for a in s:
        g=nmod_poly([w[a]],p)
        for b in s:
            if a!=b:
                g*=x-b
        out+=g
    return out


def band_polynomial(n,p,shift=0):
    if p>n:
        return nmod_poly([shift]+[pow(j,-1,p) for j in range(1,n+1)],p)
    P=p
    while P*p<=n:
        P*=p
    b=n//P
    assert b*b<n
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)


def complete_tests():
    below=above=fibres=0
    for q in (3,5,7,11,13,17,19,23):
        n=q*q
        Phi2=[int(i%q==0) for i in range(n-q+1)]
        for p in range(3,3*n+1,2):
            if p==q or not prime(p) or pow(p,q-1,n)==1:
                continue
            # q times the lower degree is the only possible nontrivial lift.
            assert order(p,n)==q*order(p,q)
            S=nmod_poly(Phi2,p)
            X=nmod_poly([0,1],p)
            if p<n:
                H=band_polynomial(n,p,1)
                assert H.degree()<q
                assert H.gcd(S)==1
                below+=1
                continue
            Phi=nmod_poly([1]*q,p)
            rows=[nmod_poly([pow(r+q*j,-1,p) for j in range(q)],p)
                  for r in range(1,q)]
            a=Phi
            for row in rows:
                a=a.gcd(row)
            assert a==1
            for f,_ in Phi.factor()[1]:
                w=[nmod_poly([1],p)]
                for j in range(q-1):
                    w.append((w[-1]*X)%f)
                assert not sum(w,nmod_poly([],p))
                assert any(row%f for row in rows)
                fibres+=1
            for c in (0,1,2,p-1):
                H=band_polynomial(n,p,c)
                assert H.gcd(S)==1
            above+=1
    print(f"{below} below-degree, {above} complete-fibre primes, {fibres} lower factors, four shifts")
    assert below and above and fibres


def degree_drop_controls():
    for p in (11,19,31,43):
        s=list(range(6))
        w=dict(zip(s,(1,2,3,4,5,-15)))
        N=psum(p,s,w)
        assert N and N.degree()<=len(s)-2
        for r in range(len(s),p):
            z=sum(w[a]*pow(r-a,-1,p) for a in s)%p
            prod=1
            for a in s:
                prod=prod*(r-a)%p
            assert int(N(r))==z*prod%p
        assert sum(N(r)==0 for r in range(len(s),p))<=len(s)-2
    print("exact abstract degree-drop numerator controls in four fields")


def safe_candidates():
    cases=[]
    for q in range(11,2000,2):
        if not prime(q) or not prime((q-1)//2):
            continue
        for p in range(q+2,2*q-1,2):
            if prime(p) and pow(p,(q-1)//2,q*q)==1:
                b=q*q//p
                X=nmod_poly([0,1],p)
                F=band_polynomial(q*q,p)
                Phi2=nmod_poly([int(i%q==0) for i in range(q*q-q+1)],p)
                # Do not assume absence: the specialization only restricts the candidate bank.
                G=F.gcd(X.pow_mod(q*q,F)-1)
                S=G.gcd(Phi2)
                cases.append((q,p,b,S.degree()))
    print("below-degree safe-prime candidates q<2000:",cases)


if __name__=="__main__":
    degree_drop_controls()
    complete_tests()
    safe_candidates()
