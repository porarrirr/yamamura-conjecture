from math import lcm,gcd
from functools import reduce
import sympy as s
X,T=s.symbols('X T')

def trace_poly(k):
    a,b=s.Poly(2,X),s.Poly(X,X)
    for _ in range(k): a,b=b,s.Poly(X,X)*b-a
    return a

def real_cyclo(d):
    c=s.Poly(s.cyclotomic_poly(d,X),X); m=c.degree()//2
    return s.Poly(c.nth(m),X)+sum((c.nth(m+k)*trace_poly(k) for k in range(1,m+1)),s.Poly(0,X))

def actual_B(n):
    L=lcm(*range(1,n+1)); a=[L]+[L//j for j in range(1,n+1)]
    c=[sum(a[i]*a[i+k] for i in range(n+1-k)) for k in range(n+1)]
    return s.Poly(c[0],X)+sum((c[k]*trace_poly(k) for k in range(1,n+1)),s.Poly(0,X))

def exact(q):
    B=actual_B(q*q); f=real_cyclo(q); g=real_cyclo(q*q)
    u=int(f.resultant(B.rem(f))); v=int(g.resultant(B.rem(g)))
    by=B.rem(g); content=1
    for a in range(1,(q+1)//2):
        x=trace_poly(q*a).rem(g); bx=B.compose(x).rem(g); h=(x-s.Poly(X,X)).rem(g)
        inv=s.invert(h,g); c=((bx-by)*inv**3).rem(g)
        assert all(z.q==1 for z in c.all_coeffs())
        pol=s.Poly(s.resultant(g.as_expr(),c.as_expr()+T*by.as_expr(),X),T)
        C=reduce(gcd,map(int,pol.all_coeffs()),0); content*=C
    assert (content==1)==(gcd(u,v)==1)
    assert gcd(u,v)==1 or content%gcd(u,v)==0
    print('exact',q,'content bits',content.bit_length(),'gcd bits',gcd(u,v).bit_length())

def finite(q,p,z):
    n=q*q; assert pow(z,n,p)==1 and pow(z,q,p)!=1
    a=[1]+[pow(i,-1,p) for i in range(1,n+1)]
    vals=[]
    for k in range(n):
        r=pow(z,k,p); v=0
        for c in reversed(a): v=(v*r+c)%p
        vals.append(v)
    lo=[k for k in range(1,n) if k%q==0]; hi=[k for k in range(1,n) if k%q]
    real=lambda k: vals[k]*vals[-k]%p
    lc=[k for k in lo if k<n-k]; hc=[k for k in hi if k<n-k]
    cc=sum(vals[i]==vals[j] for i in lo for j in hi)
    rc=sum(real(i)==real(j) for i in lc for j in hc)
    zero=sum(real(i)==0 for i in lc)*sum(real(j)==0 for j in hc)
    # product of linear pencils in F_p[T], cubic normalization unit at p.
    polys=[]
    for a0 in range(1,(q+1)//2):
        poly=[1]
        for j in hc:
            i=q*a0*j%n
            dx=(pow(z,i,p)+pow(z,-i,p)-pow(z,j,p)-pow(z,-j,p))%p
            c=(real(i)-real(j))*pow(dx,-3,p)%p; b=real(j)
            out=[0]*(len(poly)+1)
            for k,t in enumerate(poly): out[k]=(out[k]+t*c)%p; out[k+1]=(out[k+1]+t*b)%p
            poly=out
        polys.append(poly)
    assert any(not any(f) for f in polys)==(zero>0)
    print('finite',q,p,cc,rc,zero, 'zero pencils',sum(not any(f) for f in polys))
    return cc,rc,zero

if __name__=='__main__':
    exact(3);exact(5)
    assert finite(29,33641,9880)==(1,1,0)
    assert finite(5,601,128)==(1,0,0)
    assert finite(7,491,42)==(1,0,0)
