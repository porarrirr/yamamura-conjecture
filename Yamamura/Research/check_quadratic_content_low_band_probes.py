#!/usr/bin/env python3
"""Exact FLINT replay; no roots or number-field floats."""
from argparse import ArgumentParser
from math import gcd, isqrt, lcm
from flint import fmpz_poly, nmod_mat, nmod_poly


def char(a,p):
    b=pow(int(a)%p,(p-1)//2,p)
    return -1 if b==p-1 else b


def fields(q,p):
    D=q if q%4==1 else -q
    w=(1-D)//4
    ets=[k for k in range(p) if not (k*k+k+w)%p]
    assert len(ets)==2
    return ets


def power_transform(F,e,p):
    b=F.degree()
    if b==0:
        return nmod_poly([1],p)
    assert F.leading_coefficient()==1
    M=nmod_mat([[int(i==j+1) if j<b-1 else -int(F[i])%p
                 for j in range(b)] for i in range(b)],p)
    R=nmod_mat([[int(i==j) for j in range(b)] for i in range(b)],p)
    while e:
        if e%2:
            R=R*M
        M=M*M
        e//=2
    return R.charpoly()


def parameters(q,p):
    n=q*q
    pe=p
    while pe*p<=n:
        pe*=p
    return pe,n//pe


def fast(q,p):
    pe,b=parameters(q,p)
    assert p<=q*q and p!=q and b<p
    X=nmod_poly([0,1],p)
    Phi=nmod_poly([1]*q,p)
    S=nmod_poly([int(char(j,q)==1) for j in range(q)],p)
    F=nmod_poly([b*pow(j,-1,p)%p for j in range(1,b+1)],p)
    Y=power_transform(F,q,p)
    result={}
    for eta in fields(q,p):
        sector=Phi.gcd(S-eta)
        assert sector.degree()==(q-1)//2
        result[eta]=int(sector.resultant(F*Y))
    return result


def sub_mod(a,e,order,phi,constructor):
    cs=[0]*order
    for j,c in enumerate(a):
        if c:
            cs[j*e%order]+=int(c)
    return constructor(cs)%phi


def nested(q,A,constructor):
    n=q*q
    Phi=constructor([1]*q)
    Phi2=constructor([int(i%q==0) for i in range(n-q+1)])
    AU=A%Phi2
    def product(items,phi):
        while len(items)>1:
            items=[(items[i]*items[i+1])%phi if i+1<len(items) else items[i]
                   for i in range(0,len(items),2)]
        return items[0]
    U=product([sub_mod(AU,1+j*q,n,Phi2,constructor) for j in range(q)],Phi2)
    assert all(not c or i%q==0 for i,c in enumerate(U))
    B=(A*constructor([U[q*j] for j in range(q-1)]))%Phi
    hs=[j for j in range(1,q) if char(j,q)==1]
    C=product([sub_mod(B,j,q,Phi,constructor) for j in hs],Phi)
    eta=constructor([int(j in hs) for j in range(q)])%Phi
    return C,eta


def direct(q,p):
    pe,b=parameters(q,p)
    A=[0]*(q*q+1)
    for j in range(1,b+1):
        A[pe*j]=b*pow(j,-1,p)%p
    maker=lambda xs:nmod_poly(xs,p)
    C,eta=nested(q,maker(A),maker)
    j=next(j for j in range(1,q-1) if eta[j])
    v=int(C[j])*pow(int(eta[j]),-1,p)%p
    u=(int(C[0])-v*int(eta[0]))%p
    assert C==(u+v*eta)
    return {t:(u+v*t)%p for t in fields(q,p)}


def exact_content(q):
    n=q*q
    L=lcm(*range(1,n+1))
    C,eta=nested(q,fmpz_poly([L]+[L//j for j in range(1,n+1)]),fmpz_poly)
    j=next(j for j in range(1,q-1) if eta[j])
    b=int(C[j]//eta[j])
    a=int(C[0]-b*eta[0])
    assert C==a+b*eta
    return gcd(a,b),a,b


def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument('--exact-content',type=int,default=29)
    args=p.parse_args()
    tests=0
    for q in (5,7,29,41,59):
        D=q if q%4==1 else -q
        for p0 in range(3,min(80,q*q),2):
            pe,b=parameters(q,p0)
            if p0==q or not prime(p0) or char(D,p0)!=1 or b>12:
                continue
            assert fast(q,p0)==direct(q,p0)
            tests+=1
    assert tests>=20
    print(tests,"direct two-packet modular norm comparisons")
    r=fast(29,13)
    assert all(char(v,13)==-1 for v in r.values())
    assert args.exact_content in (0,29,41)
    if args.exact_content:
        q=args.exact_content
        g,a,b=exact_content(q)
        print(f"q={q}: exact content {g}, coefficient lengths {a.bit_length()}, {b.bit_length()}")
        if q==29:
            assert g==1
            assert all((a+b*e)%13==11 for e in r)
    print("actual q=29,p=13: both quadratic residues are nonsquares; rational product is square")
