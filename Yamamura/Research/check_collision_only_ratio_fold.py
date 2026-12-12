#!/usr/bin/env python3
"""Exact orbit tests of the Hasse ratio from collision divisors alone."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, lcm, prod
from random import Random

from flint import fmpz_poly as Z, nmod_poly as F
from sympy import n_order, totient


def chi(x,p):
    r=pow(int(x)%p,(p-1)//2,p)
    assert r in (1,p-1)
    return 1 if r==1 else -1


def oddpart(n):
    return n//(n&-n)


@cache
def factors(n,p):
    x=F([0,1],p)
    fs=tuple(f for f,k in ((x**n-1)//(x-1)).factor()[1] if k==1)
    assert sum(f.degree() for f in fs)==n-1
    return fs


def orbit_records(n,p,depths):
    fs=factors(n,p)
    assert len(depths)==len(fs)
    v=sum(f.degree()*d for f,d in zip(fs,depths))
    roots=sum(f.degree() for f,d in zip(fs,depths) if d)
    ratio=prod(chi(f(1),p) for f,d in zip(fs,depths) if d%2)
    return v,roots,ratio


def inversion_order(n,p):
    f=int(n_order(p,n))
    return f if f%2==0 and pow(p,f//2,n)==n-1 else None


def fold(n,S):
    projected=pow(S,oddpart(int(totient(n))),n)
    assert projected in (1,n-1)
    return (1 if projected==1 else -1)*(1 if S%4==1 else -1)


def mixed_controls():
    rng=Random(231)
    primes=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79)
    counts=[0,0]
    for n in (25,49,81,121,169,225,289,361,441,529,729,1225):
        S=1; observed=1
        for p in primes:
            if gcd(n,p)!=1 or inversion_order(n,p) is None:continue
            for _ in range(12):
                d=[rng.randrange(7) for _ in factors(n,p)]
                v,k,r=orbit_records(n,p,d)
                assert v%2==0 and k!=1
                assert fold(n,pow(p,v//2,n*4))==r
                S=S*pow(p,v//2,n*4)%(n*4)
                observed*=r
                counts[0]+=1
        assert fold(n,S)==observed
        counts[1]+=1
    return counts


def primesquare_controls():
    rng=Random(85333)
    primes=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67)
    projections=0
    odd_collisions=0
    singleton_omissions=0
    for q in (5,7,11,13,17,19,23):
        n=q*q
        for _ in range(20):
            S=1; expected=1; odd_correction=1
            for p in primes:
                if p==q:continue
                fs=factors(n,p)
                if rng.randrange(3):
                    d=[rng.randrange(4) for _ in fs]
                else:
                    selected=rng.randrange(len(fs))
                    d=[int(i==selected) for i in range(len(fs))]
                v,k,r=orbit_records(n,p,d)
                if k<2:
                    assert r==1 or k==1
                    singleton_omissions+=int(k==1 and v%2==1)
                    continue
                if v%2:
                    j=next(i for i,f in enumerate(fs) if f.degree()%2)
                    d[j]+=2 if d[j]==0 else 0
                    d[j]+=1
                    v,k,r=orbit_records(n,p,d)
                assert v%2==0
                S=S*pow(p,v//2,4*q)%(4*q)
                expected*=r
                if int(n_order(p,q))%2:
                    odd_correction*=r*chi((-1)**(v//2),p)
                    odd_collisions+=1
            projected=pow(S,oddpart(q-1),q)
            assert projected in (1,q-1)
            ans=(1 if projected==1 else -1)*(1 if S%4==1 else -1)*odd_correction
            assert ans==expected
            if q%4==3:
                from sympy import jacobi_symbol
                assert ans==int(jacobi_symbol(q,S))*odd_correction
            projections+=1
    return projections,odd_collisions,singleton_omissions


def linear_resultant(P,A):
    values=[int(P.resultant(A+j)) for j in range(P.degree()+1)]
    u=Fraction(0)
    for k in range(1,len(values)):
        values=[b-a for a,b in zip(values,values[1:])]
        u+=Fraction((-1)**(k-1)*values[0],k)
    assert u.denominator==1
    return int(P.resultant(A)),int(u)


def actual_25():
    n=25;q=5;p=31
    L=lcm(*range(1,n+1))
    A=Z([L]+[L//j for j in range(1,n+1)])
    G=Z([1]*n)
    W,J=linear_resultant(G,A)
    support=gcd(W,J)
    assert support in (31,31**2) and W%31**2==0 and W%(31**3)
    assert W%(11**2) and W%11==0
    U=F(list(A),p)
    g=F([1]*n,p).gcd(U)
    assert g==F([8,-6,1],p)
    for x in (2,4):
        z=pow(x,p,p*p)
        assert pow(z,n,p*p)==1 and int(A(z))%p**2 and int(A(z))%p==0
    C=31
    assert chi(g(1),p)==-1 and chi(-g(1),p)==1
    assert pow(C,oddpart(q-1),q)==1 and C%4==3
    assert chi(W//p**2,p)==-1
    print('actual n=25: W_C=31², outside odd valuation at 11, ratio=-1; collision angular unit nonsquare')


if __name__=="__main__":
    print('common inversion projections / degrees',mixed_controls())
    print('prime square aggregates / odd-order collision factors / odd singleton omissions',primesquare_controls())
    fs=factors(49,23)
    I=[i for i,f in enumerate(fs) if f.degree()==3 and f[0] and (F([1]+[0]*6+[-1],23)%f).degree()<0]
    assert len(I)==2
    for b,expected in ((3,-1),(5,1)):
        ds=[0]*len(fs); ds[I[0]]=1; ds[I[1]]=b
        v,k,r=orbit_records(49,23,ds)
        assert k==6 and r*chi((-1)**(v//2),23)==expected
    print('reciprocal pair correction: (1,3) gives −1; (1,5) gives +1')
    actual_25()
