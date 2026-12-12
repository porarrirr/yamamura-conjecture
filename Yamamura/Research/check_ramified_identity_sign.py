#!/usr/bin/env python3
"""Exact odd-prime Hasse sign in the sole non-unimodular tame fibre."""
from math import lcm
from flint import nmod_poly

def fibre(n,p):
    a,m,e,b = 1,n,1,n
    while m%p==0:
        a*=p
        m//=p
    while b>=p:
        e*=p
        b//=p
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    g=(X.pow_mod(m,H)-1).gcd(H)
    assert a>1 and g.degree()==1 and H(1)==0
    return a,m

def diagonal(h, a, p, initial_k):
    """Diagonal (depth, unit mod p) via orthogonal congruence, not similarity."""
    mod=p**initial_k
    B=[[h[(-i-j)%a] for j in range(a-1)] for i in range(a-1)]
    data=[]
    depth=0
    while B:
        d=len(B)
        i=next((i for i in range(d) if B[i][i]%p),None)
        if i is None:
            off=next(((i,j) for i in range(d) for j in range(i) if B[i][j]%p),None)
            if off is None:
                if depth+1>=initial_k:
                    return None
                depth+=1
                mod//=p
                B=[[t//p for t in row] for row in B]
                continue
            i,j=off
            for k in range(d):
                B[i][k]=(B[i][k]+B[j][k])%mod
            for k in range(d):
                B[k][i]=(B[k][i]+B[k][j])%mod
        B[0],B[i]=B[i],B[0]
        for r in B:
            r[0],r[i]=r[i],r[0]
        u=B[0][0]
        data.append((depth,u%p))
        inv=pow(u,-1,mod)
        for i in range(1,d):
            c=B[i][0]*inv%mod
            for j in range(i,d):
                B[i][j]=B[j][i]=(B[i][j]-c*B[0][j])%mod
        B=[row[1:] for row in B[1:]]
    return data

def sign(n,p):
    a,m=fibre(n,p)
    L=lcm(*range(1,n+1))
    precision=16
    while True:
        mod=p**precision
        c=[0]*a
        c[0]=L%mod
        for j in range(1,n+1):
            c[j%a]=(c[j%a]+(L//j)%mod)%mod
        d=0
        total=sum(c)
        assert total
        while total%p==0:
            total//=p
            d+=1
        assert all(x%p**d==0 for x in c)
        assert 1<=d and a*p**(d-1)<=n
        out=[]
        for weights in ((1,-2,1),(1,-1)):
            h=[sum(w*c[(i-j)%a] for j,w in enumerate(weights))%mod for i in range(a)]
            data=diagonal(h,a,p,precision)
            if data is None:
                break
            odd=sum(e%2 for e,u in data)
            valuation=sum(e for e,u in data)
            assert valuation%2==0, "unimodular complement would affect the Hasse sign"
            neg=odd*(odd-1)//2*((p-1)//2)
            angular=1
            for e,u in data:
                leg=pow(u,(p-1)//2,p)
                neg+=int(leg==p-1)*(odd-e%2)
                angular=angular*u%p
            out.append((valuation,angular,(-1)**(neg%2)))
        if len(out)==2:
            return a,precision,out
        precision*=2
        assert precision<=256

def tame_companion():
    """Exact full-discriminant squareclass at 11 for 117²."""
    n,p,e,b=117**2,11,11**3,10
    L=lcm(*range(1,n+1))
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    G=nmod_poly([1]*n,p)
    h=(X.pow_mod(n,H)-1).gcd(H)//(X-1)
    assert h==nmod_poly([1,1,1],p)
    Q,rem=divmod(G,h)
    assert not rem and Q.gcd(H).degree()==0
    # H(X)^e is the reduction up to the displayed scalar, and a p-power
    # is the identity on the finite field containing the resultant.
    regular=int(Q.resultant(H))*pow((L//e)%p,n-3,p)%p
    c=[L,0,0]
    for j in range(1,n+1):
        c[j%3]+=L//j
    f,g=c[0]-c[2],c[1]-c[2]
    assert f%p==g%p==0
    f,g=f//p%p,g//p%p
    assert (f,g)==(4,3)
    unit=regular*(f*f-f*g+g*g)%p
    assert (regular,unit)==(1,2) and pow(unit,(p-1)//2,p)==p-1
    return 2,unit

if __name__=="__main__":
    for n,p,a,v in ((225,3,9,8),(115**2,5,25,24),(117**2,3,81,80),
                    (225**2,3,81,160),(231**2,3,9,8),(237**2,3,9,8)):
        actual,precision,rows=sign(n,p)
        assert actual==a and rows==[(v+sum(1 for j in range(1,a.bit_length()) if a%p**j==0),1,1),(v,1,1)]
        print(n,p,actual,precision,rows,flush=True)
    print("117² at the tame collision prime 11: (valuation, unit)", tame_companion())
