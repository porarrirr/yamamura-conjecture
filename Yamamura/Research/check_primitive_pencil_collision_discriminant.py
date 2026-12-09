#!/usr/bin/env python3
"""Exact primitive trace-pencil discriminants and the dyadic collision count."""
from fractions import Fraction
from math import comb,gcd,lcm
from flint import fmpz_poly
from sympy import n_order,primitive_root


def vp(x,p):
    k=0
    assert x
    while x%p==0:k+=1;x//=p
    return k


def interpolate(vals):
    out=[Fraction(0)]*len(vals);b=[Fraction(1)]
    while vals:
        for i,c in enumerate(b):out[i]+=vals[0]*c
        d=len(b);b=[Fraction(0)]+[c/d for c in b]
        for i in range(d):b[i]-=(d-1)*b[i+1]
        vals=[y-x for x,y in zip(vals,vals[1:])]
    assert all(c.denominator==1 for c in out)
    return fmpz_poly([c.numerator for c in out])


def trace_jet(a):
    n=len(a)-1
    m=(n+1)//2
    w=a+[0]
    x=fmpz_poly([0,1]);t0,t1=fmpz_poly([2]),x
    u0,u1=fmpz_poly([]),fmpz_poly([1])
    P=fmpz_poly([2*w[m]])
    D=fmpz_poly([])
    Q=fmpz_poly([1])
    for k in range(1,m+1):
        P+=(w[m-k]+w[m+k])*t1
        D+=(w[m-k]-w[m+k])*u1
        if k<m:Q+=t1
        t0,t1=t1,x*t1-t0
        u0,u1=u1,x*u1-u0
    return P,D,Q


def a_coeffs(n):
    L=lcm(*range(1,n+1))
    return [L]+[L//i for i in range(1,n+1)]


def doubled_digit(n):
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M and M>=8
    a=[0]*n
    for j in range(1,n+1):
        u=j;v=M
        while u%2==0:u//=2;v//=2
        a[j%n]=(a[j%n]+v*pow(u,-1,8))%8
    r=M//4
    factor={0:1,(2*r)%n:4,(-2*r)%n:4,(3*r)%n:4,(-3*r)%n:4}
    for i in range(n):
        assert (sum(c*a[(i-1+2*M-j)%n] for j,c in factor.items())
                -a[(1-i)%n])%8==0


def f_real(n):
    f=int(n_order(2,n))
    return f//2 if f%2==0 and pow(2,f//2,n)==n-1 else f


def expected(n):
    d=gcd(n,(1<<n.bit_length())-1);k=(d-1)//2;N=(n-1)//2
    assert d==1 or f_real(n)%2
    C=2*comb(k,2)+((n//d-1)//2)*comb(d,2)
    # Independent direct count of the equal or inverse quotient cosets.
    assert C==sum((i-j)%(n//d)==0
                  for j in range(1,N+1) for i in range(1,j))+sum(
                  (i+j)%(n//d)==0 for j in range(1,N+1) for i in range(1,j))
    return 4*comb(N,2)+4*C-4*k*(N-1)


def pencil(a):
    n=len(a)-1
    P,D,Q=trace_jet(a)
    y=fmpz_poly([0,1])
    U=(4-y*y)*D**2
    B=interpolate([int(Q.resultant(P**2+t*U)) for t in range(Q.degree()+1)])
    assert B.degree()==Q.degree() and B[0]!=0
    c=int(B.content())
    B0=fmpz_poly([int(z)//c for z in B.coeffs()])
    E0=fmpz_poly(list(reversed(B0.coeffs())))
    assert E0.degree()==Q.degree() and E0[E0.degree()]%2
    s=int(E0.resultant(E0.derivative()))
    ld=int(E0[E0.degree()])
    assert s%ld==0
    disc=s//ld
    assert disc and vp(disc,2)==expected(n)
    return B0,disc


def synthetic(a,n=49,p=491):
    # Two distinct above-degree marked sectors. The entire mod-8
    # actual coefficient pattern is preserved, but the derivative is not.
    z=pow(int(primitive_root(p)),p*(p-1)//n,p*p)
    xs=[pow(z,j,p*p) for j in range(n)]
    targets=[1]*n; targets[1]=p;targets[3]=p
    A=a[:]; exact=a[:n];exact[0]+=a[n]
    for i in range(n):
        v=pow(n,-1,p*p)*sum(t*pow(x,-i,p*p) for t,x in zip(targets,xs))
        A[i]+=8*((v-exact[i])*pow(8,-1,p*p)%(p*p))
    P=fmpz_poly(A)
    assert [int(P(x))%(p*p) for x in xs]==targets
    assert (1+3)%n and (1-3)%n
    return A


if __name__=="__main__":
    for n in (25,27,49,99,105,201,3249,25921):
        doubled_digit(n)
        print("dyadic collision budget",n,f_real(n),expected(n),flush=True)
        if n<=105:
            B0,disc=pencil(a_coeffs(n))
    B0,disc=pencil(synthetic(a_coeffs(49)))
    assert vp(int(B0(1)),491)==2 and vp(disc,491)>=2
    print("synthetic primitive cancellation",491,vp(int(B0(1)),491),vp(disc,491),flush=True)
