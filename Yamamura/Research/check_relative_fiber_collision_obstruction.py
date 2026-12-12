#!/usr/bin/env python3
"""Exact tests for the quadratic content and opposite-fiber obstruction."""
from math import gcd, isqrt, lcm
from flint import fmpz_poly, nmod_poly


def character(a, q):
    z = pow(a % q, (q-1)//2, q)
    return -1 if z == q-1 else z


def sub_mod(a, exponent, order, phi):
    cs = [0]*order
    for i,c in enumerate(a):
        cs[i*exponent % order] += c
    return fmpz_poly(cs) % phi


def exact_period(q):
    n=q*q
    hs=[j for j in range(1,q) if character(j,q)==1]
    Phi=fmpz_poly([1]*q)
    Phi2=fmpz_poly([int(j%q==0) for j in range(n-q+1)])
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    alpha=A%Phi2
    for u in range(1,q):
        alpha=(alpha*sub_mod(A,1+u*q,n,Phi2))%Phi2
    assert all(not c or i%q==0 for i,c in enumerate(alpha))
    B=(A*fmpz_poly([alpha[q*j] for j in range(q-1)]))%Phi
    C=fmpz_poly([1])
    for u in hs:
        C=(C*sub_mod(B,u,q,Phi))%Phi
    eta=fmpz_poly([int(j in hs) for j in range(q)]) % Phi
    D=q if q%4==1 else -q
    c=(1-D)//4
    assert (eta*eta+eta+c)%Phi==0
    j=next(j for j in range(1,q-1) if eta[j])
    b=int(C[j]//eta[j])
    a=int(C[0]-b*eta[0])
    assert C==a+b*eta
    norm=a*a-a*b+c*b*b
    assert norm==int(Phi.resultant(A))*int(Phi2.resultant(A))
    g=gcd(a,b)
    if (lambda m: 6*m<4*n<7*m)(1<<(n.bit_length()-1)):
        assert (a%4,b%4)==(D//q%4,0)
        assert character(a-b*pow(2,-1,q),q)==1
    print(f"q={q}: exact quadratic norm match, content = {g}")
    return g,norm


def anchor_7307():
    q,p=7307,102299
    n=q*q
    assert p==14*q+1 and all(q%j for j in range(2,isqrt(q)+1))
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert p%4==3 and character(q,p)==-1
    a,b=82597,64415
    assert pow(a,q,p)==pow(b,q,p)==1
    assert character(1792,q)==1
    assert pow(a,1792,p)==pow(b,-1,p)
    X=nmod_poly([0,1],p)
    d,rem=divmod(n,p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,d+1)],p)
    assert H.gcd(X.pow_mod(n,H)-1)==(X-a)*(X-b)
    for r,e in ((a,93088),(b,33108)):
        z=pow(r,p,p*p)
        top=sum(pow(z,p*j,p*p)*pow(j,-1,p*p) for j in range(1,d+1))
        terms=[pow(r,j,p)*pow(j,-1,p)%p for j in range(1,p)]
        geom=(pow(r,d,p)-1)*pow(r-1,-1,p)%p
        digit=(p+top+p*(geom*sum(terms)+pow(r,d,p)*sum(terms[:rem])))%(p*p)
        assert digit==p*e
    print("q=7307: p=102299 has content valuation one, with (q/p)=-1")


def synthetic():
    # eta^2 + eta + 2 = 0 at q=7; beta=1+2eta; C=-5 beta^2.
    # C=35 as beta^2=-7. This has too much ramified content, so
    # use beta=1+4eta, which has unit reduction at 7 and 2.
    a,b=155,40
    norm=a*a-a*b+2*b*b
    assert isqrt(norm)**2==norm and gcd(a,b)==5
    assert (a%4,b%4)==(3,0) and character(a-b*pow(2,-1,7),7)==1
    assert character(7,5)==-1
    print("q=7 synthetic square norm: dyadic and ramified data alone do not prove nonsquare")


if __name__=="__main__":
    g,W=exact_period(5)
    assert g==31 and isqrt(W)**2!=W
    g,W=exact_period(7)
    assert g==1 and isqrt(W)**2!=W
    exact_period(11)
    synthetic()
    anchor_7307()
