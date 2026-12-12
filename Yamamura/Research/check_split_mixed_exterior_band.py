#!/usr/bin/env python3
"""Exact compound-matrix sieve for mixed contacts in small bands."""
from flint import fmpz_mat, nmod_poly
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod
from sympy import factorint, isprime


def sign_insert(xs,i):
    return (-1)**sum(x>i for x in xs)


def coefficients(b):
    L=lcm(*range(1,b+1))
    return [L//j for j in range(1,b+1)]


@lru_cache(None)
def compressed(b,k):
    a=coefficients(b)
    m=b-1
    ell=a[-1]
    states=[s+(m-1,) for s in combinations(range(m-1),k-1)]
    index={s:j for j,s in enumerate(states)}
    A=fmpz_mat(len(states),len(states))
    for j,s in enumerate(states):
        A[j,j]=ell
        shift=[i+1 for i in s[:-1]]
        for i in range(m):
            if i in shift:
                continue
            t=sorted(shift+[i])
            d=m-1-t[-1]
            ii=index[tuple(x+d for x in t)]
            A[ii,j]+=sign_insert(shift,i)*a[i]
    D=abs(int(A.det()))
    assert D
    return D


def full(b,k):
    a=coefficients(b)
    m=b-1
    ell=a[-1]
    states=list(combinations(range(m),k))
    index={s:j for j,s in enumerate(states)}
    A=fmpz_mat(len(states),len(states))
    for j,s in enumerate(states):
        A[j,j]=ell**k
        if s[-1]<m-1:
            A[index[tuple(x+1 for x in s)],j]-=ell**k
        else:
            shift=[i+1 for i in s[:-1]]
            for i in range(m):
                if i not in shift:
                    A[index[tuple(sorted(shift+[i]))],j]+=ell**(k-1)*sign_insert(shift,i)*a[i]
    lead=sum(x[-1]<m-1 for x in states)
    return abs(int(A.det())),ell**(k*lead+(k-1)*(len(states)-lead))


def strip(d,b):
    for i in range(2,b+1):
        while d%i==0:
            d//=i
    return d


def certificate():
    nontrivial={
      (8,3):13,
      (10,3):11**6,(10,4):11,
      (12,3):13**5*17,(12,4):13**5*19,(12,5):13,
      (14,4):41,(14,6):17**2,
    }
    candidate=[]
    num=0
    for b in range(7,15):
        for f in range(3,(b-1)//2+1):
            num+=1
            g=strip(gcd(compressed(b,f),compressed(b,2*f)),b)
            assert g==nontrivial.get((b,f),1),(b,f,g)
            fac=factorint(g)
            assert prod(p**e for p,e in fac.items())==g and all(isprime(p) for p in fac)
            for p in fac:
                p=int(p)
                fac2=factorint(p**f-1)
                assert prod(q**e for q,e in fac2.items())==p**f-1
                assert all(isprime(q) and q<2**64 for q in fac2)
                for q,e in fac2.items():
                    q=int(q)
                    if e<2 or q<3 or p==q or (q-1)%f:
                        continue
                    if pow(p,f,q)!=1 or any(pow(p,d,q)==1 for d in range(1,f)):
                        continue
                    n=q*q
                    if p>n:
                        continue
                    P=p
                    while P*p<=n:
                        P*=p
                    candidate.append((b,f,p,q,n//P))
                    assert n//P!=b
    assert candidate==[(14,4,41,29,20)]
    print(num,"compound gcd cases: only arithmetical candidate (b,f,p,q)=(14,4,41,29) is in band 20")
    p,n=41,29**2
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//p+1)],p)
    assert H.gcd(X.pow_mod(n,H)-1)==1
    print("The out-of-band numerical candidate also has no actual contact")
    for b in range(3,8):
        for k in range(1,b):
            a,scale=full(b,k)
            assert a==scale*compressed(b,k)
    print("20 full/compressed determinants matched exactly")



def single_orbit_bands():
    expected={
        (4,3):{5:1},
        (5,3):{2017:1}, (5,4):{},
        (6,3):{7:2,29:1,1627:1}, (6,4):{7:1,193:1}, (6,5):{7:1},
        (7,3):{2939:1,19001:1,788761:1},
        (7,4):{53:1,127:1,3779:1,39359:1},
        (7,5):{31:1,43:1,101:1}, (7,6):{},
    }
    candidate=[]
    for (b,f),fac in expected.items():
        assert prod(p**e for p,e in fac.items())==strip(compressed(b,f),b)
        for p in fac:
            assert isprime(p)
            ff=factorint(p**f-1)
            assert prod(q**e for q,e in ff.items())==p**f-1
            assert all(q<2**64 and isprime(q) for q in ff)
            for q,e in ff.items():
                if e<2 or (q-1)%f or p>=q*q or q==p:
                    continue
                if pow(p,f,q)!=1 or any(pow(p,d,q)==1 for d in range(1,f)):
                    continue
                P=p
                while P*p<=q*q:P*=p
                candidate.append((b,f,p,q,q*q//P))
    assert candidate==[(6,4,7,5,3)]
    print("Single-orbit candidates in bands 1–7: the only numerical candidate is in its actual band 3, not 6")


if __name__=="__main__":
    single_orbit_bands()
    certificate()
