#!/usr/bin/env python3
"""Exact local-square and nonsquare phases with the same inert odd ideal."""
from math import lcm
from time import monotonic

from flint import nmod_poly as Poly, fmpz_mod_poly_ctx
from check_imaginary_quadratic_ratio import char, prime, q3

q,p,b = 503,2011,944


def harmonic(p,b):
    return Poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)


def geom_setup(p,H,J=None):
    X=Poly([0,1],p)
    D=X-1
    if J is not None:
        D*=J
    M=H*D
    fac=M.factor()[1]
    T=lcm(2,p,p-1,*(p**f.degree()-1 for f,e in fac if f!=X))
    assert all(e<=p for f,e in fac if f!=X)
    assert T>=max((e for f,e in fac if f==X),default=1)
    return D,M,T


def regular(n,p,H,setup):
    X=Poly([0,1],p)
    D,M,T=setup
    rem,check=divmod(X.pow_mod(n%T+T,M)-1,D)
    assert not check and rem.degree()<H.degree()
    exponent=(n-D.degree()-rem.degree())%(p-1)
    return int(H.resultant(rem))*pow(int(H.leading_coefficient()),exponent,p)%p


def divide_digits(J,ds):
    C=fmpz_mod_poly_ctx(p*p)
    f=C([int(c) for c in J.coeffs()])
    y=C([0,1]).pow_mod(p*p,f)
    assert y.pow_mod(q,f)==1
    Y=[y.pow_mod((-t)%q,f) for t in range(q)]
    S=sum((y.pow_mod(j,f)*pow(j,-1,p*p) for j in range(1,b+1)),C([]))%f
    first=[0]*q
    I=[0]+[pow(i,-1,p) for i in range(1,p)]
    for k in range(b):
        for r in range(1,p):
            first[(r-k)%q]+=I[r]
    out={}
    for c in ds:
        N=first.copy()
        for r in range(1,c+1):
            N[(r-b)%q]+=I[r]
        control=[0]*q
        for j in range(1,b*p+c+1):
            if j%p:
                control[j%q]+=I[j%p]
        assert N==control
        D=(S+p*sum((Y[t]*(N[t]%p) for t in range(q)),C([])))%f
        assert D and all(int(t)%p==0 for t in D.coeffs())
        K=Poly([int(t)//p for t in D.coeffs()],p)
        out[c]=(K,int(J.resultant(K)))
    return out


def period_qpart(T):
    t=0
    while T%q==0:
        T//=q
        t+=1
    return t


def verify():
    t=monotonic()
    assert prime(q) and prime(p) and q%24==23 and p%8==3
    assert p%q==q-1 and pow(p,2,q*q)!=1
    assert char(2,p)==char(-q,p)==-1 and char(q,p)==1
    X=Poly([0,1],p)
    H=harmonic(p,b)
    J=H.gcd(X.pow_mod(q,H)-1)
    assert J==Poly([1,368,1],p) and J(1)!=0
    assert [(f.degree(),e) for f,e in J.factor()[1]]==[(2,1)]
    assert b<2*q
    digit=divide_digits(J,(1723,1020))
    tape=geom_setup(p,H,J)
    H11=harmonic(11,9)
    tape11=geom_setup(11,H11)
    for a,k,e,c,want in ((26761,480328,43770,1723,560),(27620,495746,45175,1020,1433)):
        n=q**(2*a)
        M=1<<k
        P=p**e
        assert 3*M<2*n and 4*n<7*M and q3(n)
        assert n//P==b and n*p//P==b*p+c
        assert 2*a>=period_qpart(tape[2])
        K,V=digit[c]
        R=regular(n,p,H,tape)
        U=R*V*(n%p)%p
        assert U==want and char(U,p)==(1 if a==27620 else -1)
        print("seed",a,"digit",K,"norm",V,"regular",R,"actual normalized unit",U)
        if a==27620:
            Q=11**143302
            assert n//Q==9 and 2*a>=period_qpart(tape11[2])
            u=regular(n,11,H11,tape11)*(n%11)%11
            assert u==6 and char(u,11)==-1
            print("separate contact-free p=11 nonsquare unit",u)
    print("arithmetic replay seconds",round(monotonic()-t,2))


if __name__=="__main__":
    verify()
