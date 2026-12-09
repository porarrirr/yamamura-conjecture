#!/usr/bin/env python3
"""Exact checks for arbitrary-band dyadic cyclotomic classes and slope transfer."""
from fractions import Fraction
from math import gcd, lcm, isqrt
import sympy as sp

x = sp.Symbol('x')

def v2(a):
    return (a & -a).bit_length()-1

def normalized(m):
    Q = 1 << (m.bit_length()-1)
    return [0]+[(Q >> v2(j))*pow(j >> v2(j), -1, 8)%8 for j in range(1,m+1)]

def full_formula(m,d):
    Q = 1 << (m.bit_length()-1)
    if d == 1:
        return sum(normalized(m)) % 8
    I = int(2*m >= 3*Q)
    J = int(4*m >= 7*Q)
    return (1+4*I+4*int(Q>=4 and d==3 and not J))%8

def primitive_formula(m,d):
    assert d>1 and d%2
    C = full_formula(m,5)
    A = full_formula(m,1)*C%8
    B = full_formula(m,3)*C%8
    return pow(A,abs(int(sp.mobius(d))),8)*pow(B,abs(int(sp.mobius(d//3))) if d%3==0 else 0,8)%8

def det8(A):
    A=[row[:] for row in A]; z=1; n=len(A)
    for k in range(n):
        i=next(i for i in range(k,n) if A[i][k]%2)
        if i!=k: A[i],A[k]=A[k],A[i]; z=-z
        a=A[k][k]; z=z*a%8; ia=pow(a,-1,8)
        for i in range(k+1,n):
            c=A[i][k]*ia%8
            if c:
                for j in range(k+1,n): A[i][j]=(A[i][j]-c*A[k][j])%8
            A[i][k]=0
    return z%8

def direct_full(m,d):
    a=[0]*d
    for i,c in enumerate(normalized(m)): a[i%d]=(a[i%d]+c)%8
    return det8([[a[(i-j)%d] for j in range(d)] for i in range(d)])

def direct_primitive(m,d):
    f=sp.Poly(sp.cyclotomic_poly(d,x),x)
    r=f.degree(); co=[int(f.nth(i))%8 for i in range(r)]
    a=normalized(m)+[0]*max(0,r-m-1)
    for i in range(len(a)-1,r-1,-1):
        for j in range(r): a[i-r+j]=(a[i-r+j]-a[i]*co[j])%8
    a=a[:r]; cols=[]
    for _ in range(r):
        cols.append(a); lead=a[-1]; a=[(-lead*co[0])%8]+[(a[i-1]-lead*co[i])%8 for i in range(1,r)]
    return det8([list(row) for row in zip(*cols)])

def trim(a):
    while a and a[-1]==0:a.pop()
    return a

def rem(a,b,p):
    a=trim(a[:]); b=trim(b[:]); inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        c=a[-1]*inv%p; k=len(a)-len(b)
        for j in range(len(b)):a[k+j]=(a[k+j]-c*b[j])%p
        trim(a)
    return a

def res(a,b,p):
    a=trim(a[:]); b=trim(b[:]); ans=1
    if not a or not b:return 0
    while len(b)>1:
        r=rem(a,b,p)
        if not r:return 0
        da,db,dr=len(a)-1,len(b)-1,len(r)-1
        ans=ans*pow(b[-1],da-dr,p)*(-1 if da*db%2 else 1)%p
        a,b=b,r
    return ans*pow(b[0],len(a)-1,p)%p

def mulmod(a,b,h,p):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]=(c[i+j]+v*w)%p
    return rem(c,h,p)

def geom_mod(n,h,p):
    # (X^n, 1+...+X^(n-1)) by binary concatenation.
    a=[1]; s=[]; b=rem([0,1],h,p); t=[1]
    def add(u,v):return trim([( (u[i] if i<len(u) else 0)+(v[i] if i<len(v) else 0))%p for i in range(max(len(u),len(v)))])
    while n:
        if n&1:
            s=add(s,mulmod(a,t,h,p)); a=mulmod(a,b,h,p)
        t=add(t,mulmod(b,t,h,p)); b=mulmod(b,b,h,p); n//=2
    return s

def hmod(m,p):return [0]+[pow(j,-1,p) for j in range(1,m+1)]

def compressed(m,n,p):
    h=hmod(m,p); g=geom_mod(n,h,p)
    # Res(G_n,H_m)=Res(H_m,G_n), n odd; reduce G_n modulo H_m.
    if not g:return 0
    return pow(h[-1],n-1-(len(g)-1),p)*res(h,g,p)%p

def rational_norm(m,n):
    L=lcm(*range(1,m+1)); H=sum((L//j)*x**j for j in range(1,m+1)); G=sum(x**j for j in range(n))
    return Fraction(int(sp.resultant(G,H,x)),L**(n-1))

def run():
    fc=pc=rc=lc=tc=0
    for m in range(1,81):
        for d in range(1,46,2):
            assert direct_full(m,d)==full_formula(m,d),(m,d)
            fc+=1
        for d in range(3,46,2):
            assert direct_primitive(m,d)==primitive_formula(m,d),(m,d)
            pc+=1
    for m in (4,5,6,7,8,10,12,14,24,28,48,56):
        for d in (63,75,105,135,225):
            assert direct_primitive(m,d)==primitive_formula(m,d),(m,d)
            pc+=1
    for m in range(1,25):
        for n in (3,5,9,25):
            r=rational_norm(m,n); Q=1<<(m.bit_length()-1); u=r*Q**(n-1)
            assert u.denominator%2==1
            assert u.numerator*pow(u.denominator,-1,8)%8==full_formula(m,n)*full_formula(m,1)%8
            rc+=1
    # Direct monic resultants of p^e F_n reduced mod p against band compression.
    for p in (3,5,7,11,13,17):
        for e in (1,2):
            if p**e>180:continue
            P=p**e
            for m in range(1,min(p,6)):
                for n in (m*P|1, ((m+1)*P-1)|1):
                    if not m*P<=n<(m+1)*P or n>500:continue
                    f=[0]*(n+1)
                    for k in range(1,n+1):
                        if k%P==0:f[k]=pow(k//P,-1,p)
                    assert res([1]*n,f,p)==compressed(m,n,p),(p,e,m,n)
                    lc+=1
    # Arbitrarily large exponents without constructing degree-n polynomials.
    # Choose small m, two rational slopes per m if available, b odd; test periodicity
    # via independent modular geometric series and exact integer construction.
    for m in range(2,10):
        slopes=[]
        for v in range(2,13):
            for u in range(isqrt(m*v*v),isqrt((m+1)*v*v)+1):
                if m*v*v<u*u<(m+1)*v*v and gcd(u,v)==1:slopes.append((u,v))
            if len(slopes)>=2:break
        assert slopes
        L=lcm(*range(1,m))
        for u,v in slopes[:2]:
            J=L*2*v*int(sp.totient(2*v))
            for p in list(sp.primerange(max(m+2,5),80))[:6]:
                if gcd(p,2*v)!=1 or sum(hmod(m,p))%p==0:continue
                for b in (3,5):
                    j=J; P=p**j; assert (P-1)%(2*v*(p**L-1))==0
                    s=b+u*((P-1)//v); n=s*s
                    assert s%2 and m*P*P<=n<(m+1)*P*P
                    # Exact periodicity n == b^2 mod p^L-1; use independently
                    # reduced exponent for the huge-degree norm computation.
                    assert (n-b*b)%(p**L-1)==0
                    assert compressed(m,n%(p**L-1) or p**L-1,p)==compressed(m,b*b,p)
                    r=rational_norm(m,b*b)
                    assert compressed(m,b*b,p)==r.numerator*pow(r.denominator,-1,p)%p
                    tc+=1
    print(f'PASS: {fc} full mod-8 determinants; {pc} primitive determinants; {rc} exact rational norms; {lc} local resultant controls; {tc} slope-period controls')

if __name__=='__main__':run()
