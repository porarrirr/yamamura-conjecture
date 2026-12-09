#!/usr/bin/env python3
"""Exact reciprocal/trace discriminants and actual depth controls."""
from fractions import Fraction
from math import gcd,isqrt,lcm
from flint import fmpz_poly,nmod_poly


def polys(n,c=1):
    m=(n+1)//2; L=lcm(*range(1,n+1))
    a=[L*c]+[L//j for j in range(1,n+1)]
    aa=a+[0]
    X=fmpz_poly([0,1])
    P=fmpz_poly([2*aa[m]]);D=fmpz_poly([]);Q=fmpz_poly([1])
    t0,t1=fmpz_poly([2]),X
    u0,u1=fmpz_poly([]),fmpz_poly([1])
    for k in range(1,m+1):
        P+=(aa[m-k]+aa[m+k])*t1
        D+=(aa[m-k]-aa[m+k])*u1
        if k<m:Q+=t1
        t0,t1=t1,X*t1-t0
        u0,u1=u1,X*u1-u0
    S=P**2+(4-X**2)*D**2
    assert P.derivative()==m*D and S.derivative()==4*L*D*Q
    return fmpz_poly(a),fmpz_poly(a[::-1]),P,D,Q,S,L


def disc(P):
    n=P.degree()
    assert n>0
    a=int(P[n]); r=int(P.resultant(P.derivative()))
    assert r%a==0
    return (-1)**(n*(n-1)//2)*(r//a)


def vp(x,p):
    assert x
    v=0
    while x%p==0:v+=1;x//=p
    return v


def vr(x,p,k):
    return vp(x,p) if x%p**k else k


def identities(n,c=1):
    A,B,P,D,Q,S,L=polys(n,c)
    m=(n+1)//2
    da,dp,ds=map(disc,(A,P,S))
    rn=int(A.resultant(B))
    denom=int(A(1)*A(-1))
    p2=-rn//denom
    assert -rn==p2*denom and p2>0 and isqrt(p2)**2==p2
    pi=isqrt(p2)
    assert abs(int(P.resultant(D)))==2**(m-1)*L*c*pi
    assert dp==2**(m-1)*m**m*pi
    assert ds==da*(4**(n-1)*pi)**2
    return A,B,P,D,Q,S,da,dp,ds,pi


def pencil_content(P,D,Q):
    # Independent reconstruction of the actual resultant pencil
    # from degree(Q)+1 exact integer evaluations.
    vals=[int(Q.resultant(P+i*D)) for i in range(Q.degree()+1)]
    out=[Fraction(0)]*len(vals)
    basis=[Fraction(1)]
    while vals:
        for i,c in enumerate(basis):
            out[i]+=vals[0]*c
        j=len(basis)
        basis=[Fraction(0)]+[c/j for c in basis]
        for i in range(j):
            basis[i]-=(j-1)*basis[i+1]
        vals=[v-u for u,v in zip(vals,vals[1:])]
    assert all(c.denominator==1 for c in out)
    return gcd(*(c.numerator for c in out))


def global_budget(n):
    _,_,P,D,Q,*_=identities(n)
    j=pencil_content(P,D,Q)
    # Remove the only primes for which trace sectors may coalesce
    # or the reciprocal coordinate U is not a unit.
    coprime=j
    while gcd(coprime,2*n)>1:
        coprime//=gcd(coprime,2*n)
    assert disc(P)%(coprime**2)==0
    return j,coprime


def lift(f,y,p,k):
    q=p
    for _ in range(1,k):
        assert int(f(y))%q==0
        y+=q*((-int(f(y))//q)*pow(int(f.derivative()(y))%p,-1,p)%p)
        q*=p
    assert int(f(y))%q==0
    return y


def control(n,p,c,trace,x,want):
    A,B,P,D,Q,S,da,dp,ds,pi=identities(n,c)
    k=6
    y=lift(Q,trace,p,k)
    rr=min(vr(int(P(y)),p,k),vr(int(D(y)),p,k))
    ss=vr(int(P(y)),p,k)
    FA=nmod_poly([int(t%p) for t in A.coeffs()],p)
    FB=nmod_poly([int(t%p) for t in B.coeffs()],p)
    # This gcd consists only of the chosen reciprocal double pair.
    assert FA.gcd(FB)==nmod_poly([1,-trace,1],p)**2
    if x is None:
        assert not nmod_poly([1,-trace,1],p).roots()
        # Complex conjugation fixes the unique local prime: equal depth.
        depth=[rr,rr]
    else:
        z=pow(x,p**(k-1),p**k)
        assert pow(z,n,p**k)==1
        zi=pow(z,-1,p**k)
        assert (z+zi-y)%p**k==0
        depth=[vr(int(A(z)),p,k),vr(int(A(zi)),p,k)]
        assert rr==min(depth)
    got=(tuple(depth),rr,ss,vp(pi,p),vp(dp,p),vp(ds,p)-vp(da,p))
    assert got==want,(n,p,c,got)
    assert vp(pi,p)>=2*rr
    print(n,p,c,got,flush=True)


if __name__=="__main__":
    for n in [3,5,7,9,15,21,25,29,35,39,49,57,63,115,117,125]:
        j,c=global_budget(n)
        if n in (21,57,63,115,117,125):
            print("actual J prime-to-2n",n,c,flush=True)
    # Actual harmonic P at n=21; two synthetic constant-only controls
    # retain the harmonic derivative and expose both local branches.
    control(21,41,1,-11,None,((1,1),1,1,2,2,4))
    control(25,151,16812,-58,9,((2,1),1,1,2,2,4))
    control(25,151,5789,-58,9,((1,1),1,2,3,3,6))
