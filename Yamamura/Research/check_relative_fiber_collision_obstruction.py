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


def balanced(items,phi):
    while len(items)>1:
        items=[(items[i]*items[i+1])%phi if i+1<len(items) else items[i]
               for i in range(0,len(items),2)]
    return items[0]


def exact_period(q, check_uncompressed=True):
    n=q*q
    hs=[j for j in range(1,q) if character(j,q)==1]
    Phi=fmpz_poly([1]*q)
    Phi2=fmpz_poly([int(j%q==0) for j in range(n-q+1)])
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    AU=A%Phi2
    alpha=balanced([sub_mod(AU,1+u*q,n,Phi2) for u in range(q)],Phi2)
    assert all(not c or i%q==0 for i,c in enumerate(alpha))
    B=(A*fmpz_poly([alpha[q*j] for j in range(q-1)]))%Phi
    C=balanced([sub_mod(B,u,q,Phi) for u in hs],Phi)
    eta=fmpz_poly([int(j in hs) for j in range(q)]) % Phi
    D=q if q%4==1 else -q
    c=(1-D)//4
    assert (eta*eta+eta+c)%Phi==0
    j=next(j for j in range(1,q-1) if eta[j])
    b=int(C[j]//eta[j])
    a=int(C[0]-b*eta[0])
    assert C==a+b*eta
    norm=a*a-a*b+c*b*b
    if check_uncompressed:
        assert norm==int(Phi.resultant(A))*int(Phi2.resultant(A))
    g=gcd(a,b)
    if (lambda m: 6*m<4*n<7*m)(1<<(n.bit_length()-1)):
        assert (a%4,b%4)==(D//q%4,0)
        assert character(a-b*pow(2,-1,q),q)==1
    print(f"q={q}: exact quadratic norm, content = {g}")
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
    # eta^2 + eta + 2 = 0 at q=7; beta=1+4eta; C=-5 beta^2.
    a,b=155,40
    norm=a*a-a*b+2*b*b
    assert isqrt(norm)**2==norm and gcd(a,b)==5
    assert (a%4,b%4)==(3,0) and character(a-b*pow(2,-1,7),7)==1
    assert character(7,5)==-1
    print("q=7 synthetic square norm: dyadic and ramified data alone do not prove nonsquare")



def dyadic_mod8(q):
    n=q*q
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    # The odd normalization scalar disappears in the even total exponent.
    coeff=[0]*(n+1)
    coeff[M]=1
    coeff[M//2]=2
    coeff[3*M//2]=6
    for j in (1,3,5):
        coeff[j*M//4]=4
    h=[j for j in range(1,q) if character(j,q)==1]
    Phi=nmod_poly([1]*q,8)
    Phi2=nmod_poly([int(j%q==0) for j in range(n-q+1)],8)
    A=nmod_poly(coeff,8)
    def compose(a,u,order,P):
        c=[0]*order
        for j,v in enumerate(a):
            c[j*u%order]=(c[j*u%order]+int(v))%8
        return nmod_poly(c,8)%P
    alpha=A%Phi2
    for u in range(1,q):
        alpha=(alpha*compose(A,1+u*q,n,Phi2))%Phi2
    assert all(not v or i%q==0 for i,v in enumerate(alpha))
    B=(A*nmod_poly([alpha[q*j] for j in range(q-1)],8))%Phi
    C=nmod_poly([1],8)
    for u in h:
        C=(C*compose(B,u,q,Phi))%Phi
    if q%4==1:
        t=1+4*(character(-3,q)==-1)
    else:
        t=-1+4*(character(-6,q)==-1)
    assert C==t%8
    return t%8

if __name__=="__main__":
    g,W=exact_period(5)
    assert g==31 and isqrt(W)**2!=W
    g,W=exact_period(7)
    assert g==1 and isqrt(W)**2!=W
    exact_period(11)
    g,_=exact_period(41,check_uncompressed=False)
    assert g==1 and dyadic_mod8(41)==5
    print("q=41: strict modulo-8 exclusion (g=1, C=5 mod 8)")
    synthetic()
    anchor_7307()
    for q in (5,7,29,41,59,79,83,113,163):
        print(f"q={q}: exact independent quadratic content word C mod 8 = {dyadic_mod8(q)}")
