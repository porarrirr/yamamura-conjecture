#!/usr/bin/env python3
"""Residue-field and independent local Gram controls on the inert parent ratio."""
from itertools import combinations
from math import isqrt
from flint import nmod_poly, fmpz_mat, fmpz_poly

def chi(a,p):
    x=pow(int(a)%p,(p-1)//2,p)
    assert x in (1,p-1)
    return 1 if x==1 else -1

def order(p,q):
    r=p%q;f=1
    while r!=1:r=r*p%q;f+=1
    return f

def field_controls():
    used=0
    for q in (5,7,11,13,17,19):
        for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61):
            if p==q:continue
            f=order(p,q)
            if f%2:continue
            X=nmod_poly([0,1],p)
            F=nmod_poly([1]*q,p)
            as_factor=F.factor()[1]
            expected=(-1)**((pow(p,f//2)+1)//2)
            for g,e in as_factor:
                assert e==1 and g.degree()==f
                assert chi(g.resultant(1-X),p)==expected
                used+=1
    print("even residue-degree parent character controls",used,flush=True)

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

def ec(q,p,y):
    x=nmod_poly([0,1],p)
    f=x**q-y
    fs=f.factor()[1]
    assert len(fs)==1 and fs[0][0].degree()==q

def synthetic():
    # CRT-align H=(X^q-y) to exact chosen depth, plus optionally
    # the same parent lower contact at X=y.
    q,p,y=5,11,3;n=q*q
    ec(q,p,y)
    X=fmpz_poly([0,1]);G=fmpz_poly([1]*n)
    for d,e in [(2,0),(1,1),(2,2),(3,1),(1,3),(4,0)]:
        # Work mod enough p-adic precision; use exact geometric
        # Teichmueller lift of y. Return arbitrary integral weights,
        # not a new harmonic polynomial.
        M=p**8
        eta=pow(y,p**7,M)
        assert pow(eta,q,M)==1
        h=X**q-eta; k=X-eta
        # Use polynomial shifts X^q−η and X−η separately so the
        # values at the chosen actual roots have the prescribed depth.
        A=(h+p**d) if e==0 else (h+p**d)*(k+p**e)
        def matrices(A):
            cyc=X**n-1
            out=[]
            for j in (2,1):
                C=(A*(1-X)**j)%cyc
                out.append([[C[-(i+l)%n] for l in range(n-1)] for i in range(n-1)])
            return out
        def unit_marker(z):
            Q,rem=divmod(G,X-z)
            # Use division in the residue field, not Z[X]; only
            # the quotient by the monic linear factor is needed.
            assert rem[0]%p==0
            v=pow(int(Q(z)),-1,p)
            return fmpz_poly([int(c)%p for c in (1+Q*v).coeffs()])
        # 2 is a nonsquare at p=11. Thus unit_marker(z) is 2 at z
        # and 1 on all other factors. Choose a regular lower line.
        z=next(z for z in range(2,p) if z!=y and pow(z,q,p)==1)
        assert chi(2,p)==-1
        def det_angle(M):
            W=int(fmpz_mat(M).det());d=0
            while W%p==0:W//=p;d+=1
            assert d%2==0
            return chi(W,p)
        mat=matrices(A)
        if det_angle(mat[0])==-1:
            A*=unit_marker(z)
            mat=matrices(A)
        assert det_angle(mat[0])==1
        pair=list(hsign(B,p) for B in mat)
        if e==0:
            assert pair==[1,1]
        else:
            assert pair[0]==pair[1]
        if (d,e)==(1,1):
            alt=matrices(A*unit_marker(y)*unit_marker(z))
            assert det_angle(alt[0])==1
            assert list(hsign(B,p) for B in alt)==[-x for x in pair]
            print('inert lower-and-upper odd: two square-local equal pairs',tuple(pair),tuple(-x for x in pair))
        print('synthetic inert sole parent',d,e,tuple(pair),flush=True)

if __name__=='__main__':
    field_controls()
    synthetic()
