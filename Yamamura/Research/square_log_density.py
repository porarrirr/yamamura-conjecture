#!/usr/bin/env python3
"""Exact safe-prime enumeration and small residue checks, no dependencies."""
from math import isqrt, log
from fractions import Fraction
import argparse

def sieve(B):
    a=bytearray(b'\1')*(B+1)
    a[:2]=b'\0\0'
    for p in range(2,isqrt(B)+1):
        if a[p]:
            a[p*p:B+1:p]=b'\0'*((B-p*p)//p+1)
    return a

def primes(B):
    a=sieve(B)
    return [(2*r+1,r) for r in range(5,(B-1)//2+1,4) if a[r] and a[2*r+1]]

def check(B):
    ps=primes(B)
    mu=0.0
    for p,r in ps:
        mu+=log(1.5)/log(p)*(r-1)/(2*r)
    # For B<=10^8: log(3/2)>2/5, log(p)<19, (r-1)/(2r)>=2/5.
    lower=Fraction(4*len(ps),475)
    upper=1/(1+lower)
    print('B',B,'prime pairs',len(ps),'last',ps[-1] if ps else None)
    print('mean (informational)',mu,'numerical survivor bound',1/(1+mu))
    print('certified mean lower',lower,'certified survivor bound',upper,float(upper))
    tested=0
    for p,r in ps:
        if p>2000: break
        vals=[]
        for s in range(1,2*r,2):
            a=(pow(2,s*s,p)+1)*pow(3,-1,p)%p
            vals.append(0 if a==0 else 1 if pow(a,r,p)==1 else -1)
        assert vals.count(0)==1 and vals.count(-1)==vals.count(1)==(r-1)//2,(p,vals)
        tested+=len(vals)
    print('residue checks',tested)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('B',nargs='?',type=int,default=100_000_000);a=ap.parse_args();assert 11<=a.B<=100_000_000;check(a.B)
