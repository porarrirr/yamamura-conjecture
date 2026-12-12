"""Exact checks of singular square-tower transfer; SymPy + NumPy."""
import sympy as S
import numpy as np
from math import lcm
X=S.Symbol('x')
def vp(z,p):
    assert z
    k=0
    while z%p==0: k+=1; z//=p
    return k,int(z%p)
def base(m,p):
    L=lcm(*range(1,m+1)); H=sum(L//i*X**i for i in range(1,m+1)); G=sum(X**i for i in range(m))
    W=int(S.resultant(G,H,X)); T=W*int(H.subs(X,1))
    r=S.gcd(S.Poly(H,X,modulus=p),S.Poly(X**m-1,X,modulus=p)).degree()
    return vp(T,p)[0],r,vp(W,p),L,H

def coeffs(m,p,e):
    q=p**e; n=m*q; M=p*p; c=[0]*n; c[0]=q%M
    for k in range(1,n+1):
        a=k;b=q
        while a%p==0:a//=p;b//=p
        c[k%n]=(c[k%n]+b*pow(a,-1,M))%M
    return c

def projected_check(m,p,e):
    q=p**e;n=m*q;M=p*p;c=coeffs(m,p,e)
    for i in range(1,m+1):c[i*q%n]=(c[i*q%n]-pow(i,-1,M))%M
    assert all(x%p==0 for x in c)
    z=[0]*m
    for k,a in enumerate(c):z[k%m]=(z[k%m]+a//p)%p
    assert not any(z),(m,p,e,z)

def determinant_unit(M,p):
    # Unit pivots mod p²; remaining block divisible by p. If its
    # divided determinant is nonzero, all nonunit Smith factors are p.
    N=M.shape[0]; mod=p*p; v=0; u=1; i=0
    while i<N:
        spots=np.argwhere(M[i:,i:]%p!=0)
        if not len(spots):break
        a,b=map(int,spots[0]);a+=i;b+=i
        if a!=i:M[[a,i]]=M[[i,a]];u=-u
        if b!=i:M[:,[b,i]]=M[:,[i,b]];u=-u
        pivot=int(M[i,i]);u=u*pivot%p
        iv=pow(pivot,-1,mod)
        M[i+1:,i+1:]=(M[i+1:,i+1:]-(M[i+1:,i]*iv%mod)[:,None]*M[i,i+1:])%mod
        i+=1
    v=N-i; A=M[i:,i:]//p
    for j in range(v):
        inds=np.flatnonzero(A[j:,j]%p)
        if not len(inds):return None
        a=int(inds[0])+j
        if a!=j:A[[a,j]]=A[[j,a]];u=-u
        pivot=int(A[j,j]);u=u*pivot%p
        A[j+1:,j+1:]=(A[j+1:,j+1:]-(A[j+1:,j]*pow(pivot,-1,p)%p)[:,None]*A[j,j+1:])%p
    return v,u%p

def direct(m,p,e):
    c=np.array(coeffs(m,p,e),dtype=np.int64);n=len(c)
    i=np.arange(n-1);j=np.arange(n-1)
    M=(c[(i[:,None]-j[None,:])%n]-c[(n-1-j)%n][None,:])%(p*p)
    return determinant_unit(M,p)

def split_block(m,p,e):
    # Direct multiplication determinants by CRT on X^(p^e)-alpha,
    # using actual normalized coefficients. The alpha=1 block is G_q.
    assert (p-1)%m==0
    q=p**e;n=m*q;mod=p*p;c=coeffs(m,p,e);v=0;u=1
    for a in range(1,p):
        if pow(a,m,p)!=1:continue
        alpha=next(a+p*k for k in range(p) if pow(a+p*k,m,mod)==1)
        b=[0]*q
        for j,z in enumerate(c): b[j%q]=(b[j%q]+z*pow(alpha,j//q,mod))%mod
        if a==1:
            w=sum(b)%p;assert w
            u=u*pow(w,q-1,p)%p
        elif all(z%p==0 for z in b):
            w=sum((z//p)*pow(a,j,p) for j,z in enumerate(b))%p;assert w
            v+=q;u=u*pow(w,q,p)%p
        else:
            w=sum(z*pow(a,j,p) for j,z in enumerate(b))%p;assert w
            u=u*pow(w,q,p)%p
    return v,u

def chi(u,p): return pow(u,(p-1)//2,p)

def seed_at_one(m,p,e):
    q=p**e;n=m*q;M=p**3;z=q%M
    for k in range(1,n+1):
        a=k;b=q
        while a%p==0:a//=p;b//=p
        if b%M:z=(z+b*pow(a,-1,M))%M
    return z

if __name__=='__main__':
    cases=[(3,13),(5,11),(5,101),(9,37),(9,229),(9,367),(15,19),(15,31),(15,61),(25,401),(25,5741),(49,491)]
    for m,p in cases:
        t,r,(v,u),L,H=base(m,p);assert t==r,(m,p,t,r)
        print('base',m,p,'v(T), gcd, v(W), unit(W)',t,r,v,u)
    for m,p in [(7,11),(29,43)]:
        t,r,(v,u),L,H=base(m,p);assert t==2 and r==1 and v==0
        print('higher valuation control',m,p,t,r)
    for m,p,e in [(1,3,2),(3,5,2),(3,13,2),(5,11,2),(9,37,2),(9,229,2),(3,13,3),(5,11,3),(7,11,2)]:projected_check(m,p,e)
    print('9 coefficient-projection checks passed')
    for m,p,e in [(1,3,2),(3,5,2),(3,13,2),(5,11,2)]:
        _,_,(v,u),L,H=base(m,p); z=direct(m,p,e);q=p**e
        assert z is not None and z[0]%2==v%2 and chi(z[1],p)==chi(u,p),(m,p,e,z,v,u)
        print('full matrix',m,p,e,z)
    for m,p,e in [(3,13,2),(5,11,2),(9,37,2),(3,13,3),(5,11,3)]:
        _,_,(v,u),L,H=base(m,p);z=split_block(m,p,e)
        assert z[0]%2==v%2 and chi(z[1],p)==chi(u,p),(m,p,e,z,v,u)
        print('split CRT blocks',m,p,e,z)
    print('e=1 controls',[(m,p,direct(m,p,1)) for m,p in [(3,13),(5,11),(9,37)]])
    t,r,(v,u),_,_=base(11,683);z=split_block(11,683,1)
    assert t==r==v==1 and chi(z[1],683)!=chi(u,683)
    print('e=1 counterexample to transfer', (11,683), (v,u), z)
    for m,p,expected in [(7,11,1210),(29,43,62866)]:
        z=seed_at_one(m,p,3)
        assert z==expected and vp(z,p)[0]==2
        print('seed e=3 at 1',m,p,z)
