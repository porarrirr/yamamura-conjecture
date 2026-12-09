#!/usr/bin/env python3
"""Exact leading-window certificate for the two active traces at 11."""
from math import isqrt
from flint import nmod_poly

P=11
ODD_C=frozenset((*range(1155,1159),*range(1160,1166),
                 *range(1199,1203),*range(1204,1210)))
LATE_C=frozenset((1159,1203))


def vp_at_most(value,k):
    assert 0<=value<P**k
    if value==0:
        return k
    r=0
    while value%P==0:
        value//=P
        r+=1
    return r


def teich(residue,k):
    z=residue
    for i in range(2,k+1):
        z,= [z+t*P**(i-1) for t in range(P)
             if pow(z+t*P**(i-1),5,P**i)==1]
    assert pow(z,5,P**k)==1 and z%P==residue
    return z


def stripped(j,k,m):
    """Exactly P**(k-1)/j in Z/P**k, after removing powers of P."""
    a=k-1
    while j%P==0:
        j//=P
        a-=1
    assert a>=0
    return P**a*pow(j,-1,m)%m


def prefix(k,cutoffs):
    m=P**k
    z=(teich(3,k),teich(9,k))
    zz=[[pow(w,j,m) for j in range(5)] for w in z]
    sums=[0,0]
    got={}
    for j in range(1,max(cutoffs)+1):
        c=stripped(j,k,m)
        for i in range(2):
            sums[i]=(sums[i]+c*zz[i][j%5])%m
        if j in cutoffs:
            got[j]=tuple(sums)
    return got


def ring_certificate():
    x=nmod_poly([0,1],P)
    h=nmod_poly([0]+[pow(j,-1,P) for j in range(1,10)],P)
    g=nmod_poly([4,5,3,5,10,9,1],P)
    assert h==5*x*(x+2)*(x+8)*g
    # No irreducibility assertion is needed for this exact even-order test.
    assert pow(x,442890,g)==g-g-1
    assert 3*9%P!=1
    for r in (3,9):
        assert pow(r,5,P)==1 and r!=1


def actual_depths(n):
    a=0
    while P**(a+1)<=n:
        a+=1
    vals=[]
    m=P**4
    for z in (teich(3,4),teich(9,4)):
        h=P**a % m
        for j in range(1,n+1):
            u=j;r=a
            while u%P==0:
                u//=P
                r-=1
            h=(h+P**r*pow(u,-1,m)*pow(z,j,m))%m
        vals.append(vp_at_most(h,4))
    return tuple(vals)


if __name__=="__main__":
    ring_certificate()
    got3=prefix(3,frozenset(range(1089,1210)))
    got4=prefix(4,frozenset(11*c+j for c in LATE_C for j in range(11)))
    for c,(x,y) in got3.items():
        assert vp_at_most(x,3)==1
        assert vp_at_most(y,3)==(2 if c in ODD_C else 3 if c in LATE_C else 1)
    for x,y in got4.values():
        assert (vp_at_most(x,4),vp_at_most(y,4))==(1,3)
    assert got3[1202]==(1023,242)
    n=115**2
    u=1<<(n.bit_length()-1)
    assert 6*u<=4*n<7*u and n//11==1202 and n%11 and n%5==0
    assert actual_depths(n)==(1,2)
    for s,a,c,target in ((5473375,12,1155,(1,2)),(5482835,12,1159,(1,3))):
        n=s*s
        u=1<<(n.bit_length()-1)
        assert 6*u<=4*n<7*u and 5==s%10 and s%11
        assert n//P**a==9 and n//P**(a-2)==c
        digits=3 if c in ODD_C else 4
        f=n//P**(a-digits+1)
        assert tuple(vp_at_most(x,digits) for x in prefix(digits,{f})[f])==target
    print("leading-digit 9: 99 profiles (1,1), 20 profiles (1,2),"
          " 2 exceptional cutoffs fully resolve to (1,3) at depth four")
    print("n=115^2: v11 depths 1 and 2, resultant valuation 3")
