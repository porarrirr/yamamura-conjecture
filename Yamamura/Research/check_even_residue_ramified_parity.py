"""Exact finite checks for the even-residue ramified parity candidate.
Requires SymPy and NumPy; no floating point arithmetic.
"""
from fractions import Fraction
from math import gcd, lcm, isqrt
import sympy as s
import numpy as np


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def normalized_harmonic(m,p,h,mod):
    Q=p**h
    total=0
    for j in range(1,m+1):
        d=gcd(Q,j)
        total=(total+(Q//d)*pow(j//d,-1,mod))%mod
    return total


def full_val(n,p,K=5):
    # Multiplication by normalized F_n in the monic quotient by G_n.
    # Fold the X^n term to 1, then subtract the X^(n-1) coefficient.
    mod=p**K; Q=1
    assert mod**2 < 2**63
    while Q*p<=n: Q*=p
    c=[0]*n; c[0]=Q%mod
    for j in range(1,n+1):
        d=gcd(Q,j); c[j%n]=(c[j%n]+(Q//d)*pow(j//d,-1,mod))%mod
    c=np.array(c,dtype=np.int64)
    idx=np.arange(n-1)
    mat=(c[(idx[:,None]-idx[None,:])%n]-c[(n-1-idx)%n][None,:])%mod
    V=0
    while len(mat):
        assert mod>1, 'insufficient precision'
        if mat[0,0]%p==0:
            ix=np.argwhere(mat%p!=0)
            if not len(ix):
                V+=len(mat); mat//=p; mod//=p; continue
            i,j=ix[0]; mat[[0,i]]=mat[[i,0]]; mat[:,[0,j]]=mat[:,[j,0]]
        inv=pow(int(mat[0,0]),-1,mod)
        scale=mat[1:,0]*inv%mod
        mat=(mat[1:,1:]-scale[:,None]*mat[0,1:])%mod
    return V


x=s.Symbol('x')
for p,m in [(11,63),(11,111),(13,105),(19,115),(89,45)]:
    assert prime(p) and m%p and m*p%4==1
    h=0; Q=1
    while Q*p<=m: Q*=p; h+=1
    b=m//Q
    H=s.Poly(sum(pow(j,-1,p)*x**j for j in range(1,b+1)),x,modulus=p)
    G=s.Poly.from_list([1]*m,x,modulus=p)
    gg=s.gcd(H,G); fs=s.factor_list(gg)[1]
    mod=p**(h+2); seed=normalized_harmonic(m,p,h,mod)
    assert gg.degree()>0 and all(f.degree()%2==0 for f,k in fs)
    assert seed and (seed+p**(h+1))%mod
    print(p,m,h,b,gg.as_expr(),seed,(seed+p**(h+1))%mod,flush=True)
for m,p,expected in [(63,11,22),(111,11,32),(105,13,26),(7,3,5)]:
    V=full_val(m*p,p); assert V==expected
    print('full',m*p,p,V,flush=True)
# Fixed-multiplier reductions; do not assume residuals are prime.
C17=3291855217788766371403458060280556940111412747926432915710440592268574534806293525363272708840687106737151
C19=5942761558389119099738222614496341082845168296500575080811434287831046452970329140954284139920116733022395610793688507947842275746156709289
for m,cofactor,factors,yf in [(17,C17,[647,17443],[37,1138979]),(19,C19,[93788553883],[3,37,7440427])]:
    L=lcm(*range(1,m+1)); H=sum((L//j)*x**j for j in range(1,m+1))
    P=int(s.resultant(sum(x**j for j in range(m)),H,x))
    assert P==cofactor*s.prod(factors) and int(H.subs(x,1))==s.prod(yf)
    assert all(prime(q) for q in factors+yf)
    for q in yf:
        if q<=m or m*q%4!=1: continue
        h=normalized_harmonic(m,q,0,q*q)
        assert h and (h+q)%(q*q) and int(s.n_order(q,m))%2==0
        print('identity exception removed',m,q,h,(h+q)%(q*q),flush=True)
# Independent check of the identity-depth correction in the negative control.
z=9*(1+sum((Fraction(1,j) for j in range(1,22)),Fraction()))
t=0
while z.numerator%3==0: z/=3; t+=1
assert t==3 and (1+min(1,max(0,(t-1)//2)))%2==0
print('all checks passed',s.__version__,np.__version__)
