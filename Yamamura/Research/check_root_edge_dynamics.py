#!/usr/bin/env python3
"""Exact resultant certificate for the two-step root-edge reciprocity cut."""

from math import gcd
import resource
import sys
import time

import flint
from flint import fmpz_poly, nmod_poly
import sympy as sp


# Exponents at (5,7,11,107,613) in the odd part of the two-resultant gcd.
# In each pair, the positive return is listed first.
ROWS = (
    (2,0,4,0,0), (3,2,4,2,0),
    (6,2,10,2,0), (9,0,10,0,0),
    (14,0,18,0,0), (18,2,22,2,0),
    (30,2,36,2,0), (34,0,38,0,2),
    (62,0,66,0,0), (66,2,76,2,0),
    (126,2,130,2,0), (130,0,136,0,0),
    (254,0,258,0,0), (258,2,262,2,0),
    (510,2,516,2,0), (514,0,518,0,0),
)
PRIMES = (5,7,11,107,613)


def modpow(a,n,M):
    result=fmpz_poly([1])
    while n:
        if n%2:
            result=result*a%M
        a=a*a%M
        n//=2
    return result


def exact_resultants():
    W=fmpz_poly([0,1])
    P=fmpz_poly([6,3,2])
    Q=fmpz_poly([2,3,6])
    U=-W**4*P
    V=Q
    K=W**4*(6*V**2+3*U*V+2*U**2)+2*V**2+3*U*V+6*U**2
    coeff=[int(K[i]) for i in range(17)]
    assert coeff==[8,24,66,72,60,0,51,144,360,144,51,0,60,72,66,24,8]
    H=8
    monic=fmpz_poly([coeff[i]*H**(15-i) for i in range(16)]+[1])
    # A/B is the increment y=x^(p-2)=-x^2*P(x)/Q(x) when W=8*x.
    A=fmpz_poly([0,0,-6*H**2,-3*H,-2])
    B=fmpz_poly([2*H**4,3*H**3,6*H**2])
    assert all(sp.isprime(p) for p in PRIMES)
    rows=[]
    for m in range(1,9):
        for sign in (1,-1):
            e=2**m-sign
            k=m*2**(m-1)
            C=(modpow(A,e,monic)-modpow(B,e,monic))%monic
            D=(modpow(W,e,monic)*modpow(A,k,monic)-
               H**e*modpow(B,k,monic))%monic
            g=gcd(int(monic.resultant(C)),int(monic.resultant(D)))
            assert g!=0
            g//=g&-g
            exponents=[]
            for p in PRIMES:
                v=0
                while g%p==0:
                    v+=1
                    g//=p
                exponents.append(v)
            assert g==1
            rows.append(tuple(exponents))
    assert tuple(rows)==ROWS
    return tuple(rows)


def geometric_sum(X,n,H):
    if n==0:
        return nmod_poly([1],X.modulus()),nmod_poly([],X.modulus())
    a,b=geometric_sum(X,n//2,H)
    a2=a*a%H
    b2=b*(1+a)%H
    return (a2*X%H,(b2+a2)%H) if n%2 else (a2,b2)


def lead_poly(p):
    return nmod_poly([0]+[pow(i,-1,p) for i in range(1,p-3)],p)


def stationary(p,N):
    H=lead_poly(p)
    X=nmod_poly([0,1],p)
    G=H.gcd(X.pow_mod(N,H)-1)
    if G(1)==0:
        G=G//(X-1)
    return G


def compare_direct_gate(p):
    X=nmod_poly([0,1],p)
    n=(p-2)**2
    short=2*X**2+3*X+6
    rev=6*X**2+3*X+2
    C=X**4*short+X**p*rev
    # Compare the short reindexing identity as a polynomial, not just its zeros.
    H=lead_poly(p)
    V=nmod_poly([0]*(p-H.degree())+list(reversed(H.coeffs())),p)
    assert 6*X**3*(H+V)==C
    # The fixed power relation is a polynomial divisibility at every p.
    assert p*p-(4*p-4)==n
    if p<20:
        assert (X**(p*p) - X**(4*p-4))%(X**n-1)==0
    g=stationary(p,n)
    inv=nmod_poly(list(reversed(g.coeffs())),p)
    assert g.gcd(inv).degree()==0
    return g.degree()


def full_controls():
    rows=((7,3),(31,14),(61,11),(167,55),(229,200),(463,8))
    for p,want in rows:
        n=(p-2)**2
        b=p-4
        k=n.bit_length()-1
        assert 6*2**k<=4*n<7*2**k
        assert n//p==b and n<p*p and n%p
        X=nmod_poly([0,1],p)
        H=lead_poly(p)
        assert stationary(p,n).degree()==0
        _,R=geometric_sum(X,n,H)
        out=int(H.resultant(R))*pow(pow(b,-1,p),n-1-R.degree(),p)%p
        assert out==want==int(nmod_poly([1]*n,p).resultant(H))
        assert H(1)!=0
        p2n=p*p*n
        _,R2=geometric_sum(X,p2n,H)
        u2=int(H.resultant(R2))*pow(pow(b,-1,p),p2n-1-R2.degree(),p)%p
        assert u2==pow(out,p*p,p)*pow(int(H(1)),p*p-1,p)%p
        print(f"p={p}, n={n}: unit {out}, quadratic sign "
              f"{-1 if pow(out,(p-1)//2,p)==p-1 else 1}")


def isolated_orbits():
    for p,c,r,order,want in ((937,22,322,3,739),(1801,16,600,225,209),
                            (3727,4,911,9,2638)):
        s=p-c
        n=s*s
        b,t=divmod(n,p)
        k=n.bit_length()-1
        assert sp.isprime(p) and p>c*c and b==p-2*c and t==c*c
        assert 6*2**k<=4*n<7*2**k and sp.n_order(r,p)==order
        X=nmod_poly([0,1],p)
        G=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        D=G.gcd(X.pow_mod(n,G)-1)
        if D(1)==0:
            D=D//(X-1)
        assert D==X-r and D(pow(r,-1,p))!=0
        m=p*p
        z=pow(r,p,m)
        v=sum(pow(j,-1,m)*pow(z,j,m) for j in range(1,b+1))%m
        assert v%p==0
        small=[0]+[pow(j,-1,p) for j in range(1,p)]
        ell=sum(small[j]*pow(r,j,p) for j in range(1,p))%p
        tail=sum(small[j]*pow(r,j,p) for j in range(1,t+1))%p
        geom=sum(pow(r,j,p) for j in range(b))%p
        stable=(v//p+geom*ell+pow(r,b,p)*tail)%p
        assert stable==want-1!=0
        # Independent literal critical value for the original a=1 anchor.
        large=[0]+[pow(j,-1,m) for j in range(1,b+1)]
        out,x=p,1
        for j in range(1,n+1):
            x=x*z%m
            u=j%p
            out=(out+p*small[u]*x if u else out+large[j//p]*x)%m
        assert out==p*want
        print(f"p={p}, n={n}: sole leading root {r}, normalized v=1, stable digit {stable}")


def main():
    start=time.monotonic()
    assert len(exact_resultants())==16
    assert [compare_direct_gate(p) for p in PRIMES]==[0]*5
    for p in (13,17,19,23,29,31,59,61,167):
        compare_direct_gate(p)
    full_controls()
    isolated_orbits()
    print("PASS: 16 exact resultant gcds, 5 exceptional prime tests, "
          "14 literal gates, 6 full-unit/inflation checks and 3 isolated lifts")
    print(f"Python {sys.version.split()[0]}, FLINT {flint.__version__}, SymPy {sp.__version__}; "
          f"{time.monotonic()-start:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__=="__main__":
    main()
