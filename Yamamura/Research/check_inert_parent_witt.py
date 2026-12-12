#!/usr/bin/env python3
"""Exact full and parent-sized Hasse controls for inert relative fibres."""
from itertools import combinations
from flint import fmpz_poly

def chi(a,p):
    x=pow(int(a)%p,(p-1)//2,p)
    assert x in (1,p-1)
    return 1 if x==1 else -1

def hsign(B,p):
    # Full rational symmetric elimination over integer fractions.
    from fractions import Fraction as Q
    a=[[Q(int(x)) for x in row] for row in B];d=[]
    for k in range(len(a)):
        i=next((j for j in range(k,len(a)) if a[j][j]),None)
        if i is None:
            i,j=next((j,i) for i in range(k,len(a)) for j in range(k,i) if a[i][j])
            for h in range(k,len(a)):a[i][h]+=a[j][h]
            for h in range(k,len(a)):a[h][i]+=a[h][j]
        if i!=k:
            a[k],a[i]=a[i],a[k]
            for row in a:row[i],row[k]=row[k],row[i]
        u=a[k][k];d.append(u)
        for i in range(k+1,len(a)):
            s=a[i][k]/u
            for j in range(i,len(a)):a[i][j]-=s*a[k][j];a[j][i]=a[i][j]
    dd=[]
    for x in d:
        # Square-scale the rational entry into an integer.
        v=x.numerator*x.denominator
        depth=0
        while v%p==0:v//=p;depth+=1
        dd.append((depth%2,v%p))
    H=1
    for (a,x),(b,y) in combinations(dd,2):
        H*=chi(((-1)**(a*b))*pow(x,b,p)*pow(y,a,p),p)
    return H

def phi(q):
    return fmpz_poly([1]*q), fmpz_poly([int(i%q==0) for i in range(q*(q-1)+1)])

def norm(q,A):
    F,G=phi(q);n=q*q;A=A%G
    U=fmpz_poly([1]);u=1
    for i in range(q):
        coeff=[0]*n
        for j,z in enumerate(A.coeffs()):coeff[j*u%n]=z
        U=(U*fmpz_poly(coeff))%G
        u=u*(q+1)%n
    assert all(z==0 for j,z in enumerate(U.coeffs()) if j%q)
    return fmpz_poly(U.coeffs()[::q])%F

def gram(n,A):
    X=fmpz_poly([0,1]);m=n-1
    c=(A%(X**n-1)).coeffs(); c+=[0]*(n-len(c))
    a=sum(c)
    return [[n*c[-(i+j)%n]-a for j in range(m)] for i in range(m)]

def orth(a,b):
    n=len(a);m=len(b)
    return [r+[0]*m for r in a]+[[0]*n+r for r in b]

def order(x,n):
    y=x%n;k=1
    while y!=1:
        k+=1;y=y*x%n
    return k

def controls():
    c=0;F=fmpz_poly([0,1])
    for q,p in [(3,5),(3,13),(3,31),(5,11),(5,31),(5,13),(7,29),(7,17)]:
        f=order(p,q)
        assert order(p,q*q)==q*f
        delta=(-1)**((q-1)//2)
        for A in (1+F, F**(q+1)+p, p*(2+F**q), (F**q-3+p)*(F-3+p*p)):
            U=norm(q,A)
            for B in (1,1-F):
                Z=gram(q*q,A*B)
                R=orth(gram(q,A*B),gram(q,delta*U*B))
                s=hsign(Z,p);t=hsign(R,p)
                assert s==t
                c+=1
        print(q,p,'parent degree',f,'8 Hasse comparisons',flush=True)
    print('exact full versus parent Hasse comparisons',c,flush=True)

if __name__=="__main__":controls()
