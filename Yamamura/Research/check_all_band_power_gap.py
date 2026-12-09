#!/usr/bin/env python3
"""Exact finite replay of two-sided simultaneous prime-power gaps.
Python 3.13.5, SymPy 1.14.0. Analytic size bounds are not tested here.
"""
import argparse
from math import log, isqrt
from sympy import primerange, isprime, sqrt_mod, symbols, resultant
from sympy.ntheory.modular import crt


def first_band(n, p):
    lo, hi = 0, n.bit_length()
    while lo+1<hi:
        mid=(lo+hi)//2
        if p**mid<=n: lo=mid
        else: hi=mid
    return n<2*p**lo


def cover(x, M, fixed=(3,5,7,11)):
    z=max(M+2, int(log(x)/10))
    assert z<x
    Y=int(x*log(log(x))/log(log(log(x))))
    assert x<Y<x*x
    primes=list(map(int,primerange(M+1,x+1)))
    residues={2:(1,2)}
    witnesses={}
    def mark(q,a,mod,bound):
        assert q not in residues and q>M and mod%q==0
        residues[q]=(a,mod)
        k=(a*a+Y)%q-Y
        for k in range(k,Y+1,q):
            if k: witnesses.setdefault(k,(q,bound))
    for q in primes:
        if q==2: continue
        if q<=z:
            mod=q
            while mod<=4*Y+q: mod*=q
            # Pick residue 1 mod q strictly between Y and mod-Y.
            b=1+q*((Y+q-1)//q)
            assert Y<b<mod-Y
            a=int(sqrt_mod(b,mod))
            assert a*a%mod==b
            mark(q,a,mod,mod)
        else:
            mod=q
            while mod*mod<=Y: mod*=q
            mark(q,0,mod,mod*mod)
    remaining=set(range(-Y,0))|set(range(1,Y+1))
    remaining.difference_update(witnesses)
    initial=len(remaining)
    large=0; smooth=0
    for k in sorted(remaining):
        if k in witnesses: continue
        d=abs(k)
        for q in primerange(2,z+1):
            while d%q==0: d//=q
        if d>1:
            assert d>x and isprime(d)
            mark(d,0,d,d*d)
            large+=1
        else:
            step=4*abs(k)
            q=1+step*(Y//step+1)
            while q in residues or not isprime(q): q+=step
            a=int(sqrt_mod(k,q))
            congruent=range((k+Y)%q-Y,Y+1,q)
            a=next(a+t*q for t in range(q) if all(((a+t*q)**2-j)%(q*q) for j in congruent))
            assert (a*a-k)%q==0 and (a*a-k)%(q*q)!=0
            mark(q,a,q*q,q*q)
            smooth+=1
    assert len(witnesses)==2*Y
    r,A=map(int,crt([v[1] for v in residues.values()],[v[0] for v in residues.values()]))
    assert all(r%mod==a%mod for a,mod in residues.values())
    # Two distinct forced divisors >M for zero offset.
    zero=[q for q in primes if q>z]
    assert len(zero)>=2
    Q=1<<(2*A.bit_length()-2)
    threshold=M*max(b for q,b in witnesses.values())+Y
    while True:
        lo=isqrt((3*Q-1)//2)+1; hi=isqrt((7*Q-1)//4)
        s=lo+(r-lo)%A
        n=s*s
        if lo>=A and n>threshold and s<=hi and all(first_band(n,p) for p in fixed): break
        Q*=2
    assert s%2 and 3*Q<2*n and 4*n<7*Q
    assert all(s%q==0 for q in zero)
    for k,(q,bound) in witnesses.items():
        v=n-k
        assert v%q==0 and n-k>M*bound and q>M
        power=1
        while v%q==0: v//=q; power*=q
        assert power<bound and v>M
        # n-k=m*p**e would imply p=q (q>M), then v=m<=M.
    print(f'x={x} M={M} Y={Y} initial={initial} large={large} smooth={smooth} modulus_bits={A.bit_length()} degree_bits={n.bit_length()} offsets={len(witnesses)} zero_primes={zero[:2]}',flush=True)


def dyadic_controls():
    X=symbols('X'); count=0
    for n in range(9,100,2):
        Q=1<<(n.bit_length()-1)
        if not 3*Q<2*n or not 4*n<7*Q: continue
        A=0
        for k in range(1,n+1):
            t=k&-k
            A+=(Q//t*pow(k//t,-1,8)%8)*X**k
        G=sum(X**j for j in range(n))
        assert int(resultant(G,A,X))%8==1
        count+=1
    print('independent dyadic resultant controls',count,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--M',type=int,default=12); ap.add_argument('x',nargs='*',type=int,default=[100,1000,10000]); args=ap.parse_args()
    assert args.M>=2
    dyadic_controls()
    for x in args.x: cover(x,args.M)
