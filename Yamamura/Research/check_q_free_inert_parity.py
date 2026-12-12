#!/usr/bin/env python3
"""Exact q-leading, harmonic-zero, and q-depth-one inert parity certificates."""
from math import gcd
from flint import fmpz_poly, nmod_poly
from sympy import isprime

# h, conductor prime, one strict-Q3 exponent, leading q-free norm mod q.
HARMONIC_ZERO = (
    (9, 7129, 1, 2860),
    (25, 312408463, 7, 64848513),
    (49, 23982193, 1, 524101),
    (49, 578815152022967, 1, 393601212138740),
    (81, 88493, 4, 61546),
    (81, 2845201, 5, 1706552),
    (225, 439, 5, 407),
    (361, 397, 1, 358),
    (529, 397373, 3, 375735),
)

def q3(n):
    k=n.bit_length()-1
    return 6*(1<<k)<4*n<7*(1<<k)

def char(a,p):
    z=pow(int(a)%p,(p-1)//2,p)
    assert z in (0,1,p-1)
    return -1 if z==p-1 else z

def leading(h,q,direct=False):
    assert gcd(h,q)==1 and h%2
    b=h
    while b>=q:
        b//=q
    c=[pow(j,-1,q) for j in range(1,b+1)]
    if direct:
        return int(nmod_poly([1]*h,q).resultant(nmod_poly([0]+c,q)))
    # Product of the nonidentity h-th roots is 1, so drop z from S_b.
    if b==1:
        return 1
    x=nmod_poly([0,1],q)
    P=nmod_poly(c,q)*b   # monic since lc=1/b
    r=x.pow_mod(h,(x-1)*P)-1
    G,r0=divmod(r,x-1)
    assert not r0
    # Resultant swap is sign +1 (degree h-1 even).
    return (pow(c[-1],h-1,q)*int(P.resultant(G)))%q

def qfree_mod_p2(n,h,p):
    # Multiply F_n by p^nu. Retain exactly both leading valuation levels.
    assert n%h==0 and p<=n
    top=1
    while top*p<=n:top*=p
    step=top//p
    mod=p*p
    a=[0]*h
    a[0]=top%mod
    for s in range(1,n//step+1):
        c=pow(s//p,-1,mod) if s%p==0 else p*pow(s,-1,p)
        j=s*step%h
        a[j]=(a[j]+c)%mod
    # Exact integer resultant of representatives gives the congruence mod p².
    return int(fmpz_poly([1]*h).resultant(fmpz_poly(a)))%mod

def harmonic_zero():
    for h,q,e,target in HARMONIC_ZERO:
        assert h<q<2**64 and isprime(q) and q3(h*q**(2*e))
        assert sum(pow(j,-1,q) for j in range(1,h+1))%q==0
        assert sum(pow(j,-1,q*q) for j in range(1,h+1))%(q*q)!=0
        assert leading(h,q)==leading(h,q,True)==target
        assert char(target,q)==-1
        print('harmonic-zero gate:',h,q,e,target,'strict Q3',h*q**(2*e))
    assert q3(9*53**2) and leading(9,53)==leading(9,53,True)==41 and char(41,53)==-1

def angular():
    # These two tower shapes have q=1 mod h, so the folded jet is
    # formally constant in e>=1; check multiple e, not as an inference.
    for h,q,residue,wchar,test_e in ((9,37,11,1,(1,2,3)),(81,2917,1995,-1,(1,2,12))):
        assert q%h==1 and leading(h,q)==leading(h,q,True)==0
        for e in test_e:
            assert qfree_mod_p2(h*q**(2*e),h,q)==q*residue
        assert char(residue,q)==wchar
        print('ramified-stripped gate:',h,q,residue,wchar)
    assert q3(81*2917**24)

def explicit():
    n=9*7129**2
    for p,res in ((13,104),(103,1236)):
        assert isprime(p) and char(p,7129)==-1
        assert qfree_mod_p2(n,9,p)==res
        assert res%p==0 and res%(p*p)!=0
        print('actual odd valuation 1 at inert p:',p,'q-free residue mod p²:',res)

if __name__=='__main__':
    harmonic_zero()
    angular()
    explicit()
