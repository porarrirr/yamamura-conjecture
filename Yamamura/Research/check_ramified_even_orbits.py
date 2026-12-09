#!/usr/bin/env python3
"""Replay for even-residue-degree ramified orbit parity. Python + NumPy."""
from math import lcm, isqrt
import numpy as np
import sympy as sp


def vp(x,p):
    assert x
    v=0
    while x%p==0:
        x//=p; v+=1
    return v


def leading(n,p):
    e=0
    while n>=p:
        n//=p; e+=1
    return e,n


def normalized_coeffs(n,p,k):
    e,_=leading(n,p); M=p**k
    c=[p**e%M]
    for i in range(1,n+1):
        v=vp(i,p); c.append(p**(e-v)*pow(i//p**v,-1,M)%M)
    return c


def determinant_valuation(A,p,k):
    """Exact iff returned; factoring p from every row of an all-nonunit block."""
    M=p**k; assert M*M < 2**63
    A=np.array(A,dtype=np.int64)%M; val=0
    while len(A):
        where=np.argwhere(A%p!=0)
        if len(where)==0:
            val+=len(A); A//=p; M//=p
            assert M>1, 'insufficient p-adic precision'
            continue
        i,j=map(int,where[0]); A[[0,i]]=A[[i,0]]; A[:,[0,j]]=A[:,[j,0]]
        if len(A)==1: return val
        mult=(A[1:,0]*pow(int(A[0,0]),-1,M))%M
        A=(A[1:,1:]-mult[:,None]*A[0,1:])%M
    return val


def full_resultant_valuation(n,p,k=6):
    c=normalized_coeffs(n,p,k); M=p**k
    # In Z/M[X]/G_n, X^n=1 and X^(n-1)=-sum_{i=0}^{n-2} X^i.
    c[0]=(c[0]+c.pop())%M
    a=np.array(c,dtype=np.int64)
    rows=[]
    for j in range(n-1):
        r=np.roll(a,j); rows.append((r[:-1]-r[-1])%M)
    return determinant_valuation(rows,p,k)


def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]=(c[i+j]+u*v)%p
    return c


def identity_prediction(n,p,k=6):
    a=vp(n,p); m=n//p**a; h,b=leading(m,p)
    z=sum(normalized_coeffs(n,p,k))%p**k
    assert z, 'identity value precision insufficient'
    t=vp(z,p)
    return min(a,max(0,(t-h)//2)),t


def identity_layer_valuation(n,p,j,k=6):
    """Independent norm in the monic quotient Phi_{p^j}."""
    step=p**(j-1); q=p**j; d=q-step; M=p**k
    c=normalized_coeffs(n,p,k); r=[0]*q
    for i,u in enumerate(c):r[i%q]=(r[i%q]+u)%M
    a=np.array(r,dtype=np.int64); rows=[]
    for i in range(d):
        z=np.roll(a,i)
        rows.append((z[:d]-np.tile(z[d:],p-1))%M)
    return determinant_valuation(rows,p,k)


def main():
    p=11
    H=[0]+[pow(k,-1,p) for k in range(1,6)]
    assert H==[(9*u)%p for u in mul(mul(mul([0,1],[-4,1],p),[-4,1],p),[1,1,1],p)]
    assert sum(H)%p==1 and pow(4,5,p)==1 and 4!=1
    assert all((x*x+x+1)%p for x in range(p))
    # Phi_3 roots have order 3, and the only odd-degree nonzero root has order 5.
    assert 63%3==0 and 63%5!=0 and 63%p!=0 and leading(63,p)==(1,5)
    n=63*p
    V=full_resultant_valuation(n,p)
    assert V%2==0
    print('direct singular full norm: n,p,V,v_p(D) =',n,p,V,1-leading(n,p)[0]*(n-1)+V)
    # Direct identity-layer norm checks, including deep singular controls.
    count=0; deep=0
    for p in (3,5,7,11):
        for a in (1,2):
            if p**a>49:continue
            for m in range(1,32,2):
                if m%p==0:continue
                n=m*p**a; h,_=leading(m,p)
                c,t=identity_prediction(n,p)
                vals=[]
                for j in range(1,a+1):
                    e=(p-1)*p**(j-1)
                    v=min(e*t,e*(h+2*(a-j))+p**j)
                    actual=identity_layer_valuation(n,p,j)
                    assert actual==v,(n,p,j,t,v,actual)
                    vals.append(actual);count+=1
                assert sum(vals)%2==c%2
                deep+=c>0
                if c>0: print('deep identity control:',n,p,t,c)
    print('identity layer checks:',count,'deep cases:',deep)
    x=sp.Symbol('x'); full=0; singular=0
    for p in (3,5,7,11,13):
        for n in range(5,202,4):
            if n%p: continue
            a=vp(n,p); m=n//p**a; h,b=leading(m,p)
            H=sp.Poly.from_list([pow(i,-1,p) for i in range(b,0,-1)]+[0],x,modulus=p)
            G=sp.Poly.from_list([1]*m,x,modulus=p)
            g=sp.gcd(H,G)
            # No odd-degree nonidentity factor: gcd with X^(p^j)-X for all odd j<=deg(g).
            if g.degree()>0:
                xx=sp.Poly(x,x,modulus=p).rem(g)
                z=xx; good=True
                for j in range(1,g.degree()+1):
                    z=(z**p).rem(g)
                    if j%2 and sp.gcd(g,z-xx).degree()>0: good=False; break
                if not good: continue
            c,t=identity_prediction(n,p)
            assert full_resultant_valuation(n,p)%2==c%2,(n,p,c,t)
            full+=1; singular+=g.degree()>0
    print('small direct full-resultant parity checks:',full,'singular:',singular)
    for m,fac in [(17,[37,1138979]),(19,[3,37,7440427])]:
        L=lcm(*range(1,m+1)); y=sum(L//i for i in range(1,m+1))
        assert y==int(sp.prod(fac))
        assert all(q>=2 and all(q%d for d in range(2,isqrt(q)+1)) for q in fac)
    n=17*37; assert leading(n,7)[1]==1 and pow(n%7,3,7)==6
    n=19*7440427; assert leading(n,5)[1]==2
    u=n*(pow(2,n,5)+1)*pow(3,-1,5)%5
    assert u==3 and pow(u,2,5)==4
    print('fixed-multiplier identity exceptions independently certified')

if __name__=='__main__':main()
