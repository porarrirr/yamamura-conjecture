#!/usr/bin/env python3
"""Factor-free full pencil content and pure ramified thresholds."""
from math import comb, gcd, isqrt, lcm
from fractions import Fraction
import sys

from flint import fmpz_poly
from sympy import factorint, primerange


def integer_poly(pol):
    assert all(c.denominator == 1 for c in pol)
    return fmpz_poly([c.numerator for c in pol])


def interpolate(values):
    """Newton forward differences, then convert the monomial coefficients."""
    r = len(values) - 1
    coeffs = [Fraction(0)] * (r+1)
    basis = [Fraction(1)]
    row = [int(x) for x in values]
    while row:
        for j,c in enumerate(basis):
            coeffs[j] += row[0]*c
        d = len(basis)
        basis = ([Fraction(0)] + [c/d for c in basis])
        for j in range(d):
            basis[j] -= (d-1)*basis[j+1]
        row = [v-u for u,v in zip(row,row[1:])]
    return integer_poly(coeffs)


def polys(n):
    r=(n-1)//2
    m=r+1
    L=lcm(*range(1,n+1))
    a=[L]+[L//j for j in range(1,n+1)]+[0]
    P=fmpz_poly([2*a[m]])
    D=fmpz_poly([0])
    Q=fmpz_poly([1])
    X=fmpz_poly([0,1])
    c0,c1=fmpz_poly([2]),X
    u0,u1=fmpz_poly([0]),fmpz_poly([1])
    for k in range(1,m+1):
        P+=(a[m-k]+a[m+k])*c1
        D+=(a[m-k]-a[m+k])*u1
        if k<=r:Q+=c1
        c0,c1=c1,X*c1-c0
        u0,u1=u1,X*u1-u0
    assert P.derivative()==m*D
    return r,L,fmpz_poly(a[:-1]),P,D,Q


def vp(x,p):
    a=0
    assert x
    while x%p==0:
        x//=p;a+=1
    return a


def counts(n,A,L):
    return {int(p):min(a,max(0,(a+vp(A(1),int(p))-vp(L,int(p)))//2))
            for p,a in factorint(n).items()}


def integer_replay(n):
    r,L,A,P,D,Q=polys(n)
    X=fmpz_poly([0,1])
    G=(4-X**2)*D**2
    b=interpolate([Q.resultant(P**2+t*G) for t in range(r+1)])
    j=interpolate([Q.resultant(P+t*D) for t in range(r+1)])
    # Independent direct resultant for B(1).
    norm=fmpz_poly([1]*n).resultant(A)
    assert b(1)==norm*2**(n-1)
    assert b[0]==Q.resultant(P)**2
    assert b[r]==n*Q.resultant(D)**2
    correction=1
    for p,k in counts(n,A,L).items():correction*=p**k
    assert b.content()==j.content()**2*correction
    M=1 << (n.bit_length()-1)
    d0=gcd(n,2*M-1)
    assert vp(j.content(),2)==(d0-1)//2
    assert vp(b(1)//b.content(),2)==n-d0
    b0=[int(z//b.content()) for z in b.coeffs()]
    multiplicity=next(k for k in range(len(b0))
                      if sum(b0[j]*comb(j,k) for j in range(k,len(b0)))%2)
    assert multiplicity==(n-d0)//2
    # Compare pure conductors to actual integer cyclotomic resultants.
    for p,k in counts(n,A,L).items():
        digs=[]
        for h in range(1,vp(n,p)+1):
            row=[int(j%p**(h-1)==0) for j in range(p**h-p**(h-1)+1)]
            R=fmpz_poly(row).resultant(A)
            digs.append(vp(R,p)%2)
        assert digs==[0]*(vp(n,p)-k)+[1]*k
    return correction


def analyze_tree(p,D=42):
    """Exact p-adic harmonic tree; a nonempty frontier means NOT closed."""
    M=p**D
    H=[[0]*p for _ in range(D)]
    for r in range(1,p):
        inv=pow(r,-1,M);z=inv
        for j in range(D):
            H[j][r]=(H[j][r-1]+z)%M;z=z*inv%M
    nodes=[(0,0,D,0)]
    J2=[]
    frontier=[]
    for k,s,e,depth in nodes:
        E=e-1;m=p**E
        if E<2:
            frontier.append(k)
            continue
        power_sums=[0]*E
        for t in range(E):
            power_sums[t]=(k**(t+1)-sum(comb(t+1,j)*power_sums[j] for j in range(t)))//(t+1)
        c=(s//p+sum((-p)**t*power_sums[t]*H[t][-1] for t in range(E)))%m
        coeff=[(-p*k)**t for t in range(E)]
        for r in range(p):
            n=p*k+r
            if n==0:continue
            g=(c+sum(coeff[t]*H[t][r] for t in range(E)))%m
            if g%p==0:
                nodes.append((n,g,E,depth+1))
                if g%p**2==0:J2.append(n)
    matches=[n for n in J2 if n%2 and n%p and isqrt(n)**2==n]
    if p==11:
        assert 7 in J2
        assert max(n for n,*_ in nodes)>10**29
    return len(nodes)-1,max(d for *_,d in nodes),len(J2),len(frontier),matches


if __name__=="__main__":
    for n in [9,15,21,25,27,35,49,63]:
        r=integer_replay(n)
        assert r==(3 if n==21 else 1)
        print("actual augmented trace pencil",n,r,flush=True)
    if "--trees" in sys.argv:
        for p in map(int,primerange(3,114)):
            if p == 83:continue
            r=analyze_tree(p,52 if p==109 else 42)
            assert r[3:]==(0,[])
            print("closed harmonic tree",p,r[:3],flush=True)
