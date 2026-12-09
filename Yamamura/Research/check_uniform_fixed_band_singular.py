#!/usr/bin/env python3
"""Exact finite audit of the fixed-band singular prime count, Python stdlib."""
import math
import argparse


def primes_to(n):
    s = bytearray(b'\x01') * (n+1)
    s[:2] = b'\x00\x00'
    for k in range(2, math.isqrt(n)+1):
        if s[k]:
            s[k*k::k] = b'\x00' * ((n-k*k)//k+1)
    return [k for k in range(2,n+1) if s[k]]


def divisors(n):
    lo = [d for d in range(1, math.isqrt(n)+1) if n%d == 0]
    return lo + [n//d for d in reversed(lo) if d*d != n]


def phi(n):
    return sum(math.gcd(n,k)==1 for k in range(1,n+1))


def trim(a):
    while a and a[-1] == 0: a.pop()
    return a


def rem(a,b,p):
    a = trim(a[:]); inv = pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*inv%p
        for i,t in enumerate(b): a[k+i]=(a[k+i]-c*t)%p
        trim(a)
    return a


def mul(a,b,h,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return rem(c,h,p)


def xp(n,h,p):
    a=[1]; b=rem([0,1],h,p)
    while n:
        if n&1:a=mul(a,b,h,p)
        n//=2
        if n:b=mul(b,b,h,p)
    return a


def gcd(a,b,p):
    while b:a,b=b,rem(a,b,p)
    return a


def common_degree(n,h,p):
    a=xp(n,h,p); a=(a or [0]);a[0]=(a[0]-1)%p
    return len(gcd(h,trim(a),p))-1


def audit(limit,max_m):
    primes=primes_to(limit); pairs=singular=order_checks=prime_square_pairs=0
    extrema=[]
    for m in range(2,max_m+1):
        count=0; worst=(0,0); C=math.lcm(*range(1,m+1)); B=sum(C//j for j in range(1,m+1))
        for n in range((m+1)**2+1|1,limit+1,2):
            ds=divisors(n)[1:]; counts={d:0 for d in ds}; found=0
            q=math.isqrt(n); is_ps=(q*q==n and q in prime_set)
            for p in primes:
                if p*(m+1)<=n: continue
                if p*m>n:break
                if n%p==0:continue
                pairs+=1; count+=1
                if is_ps: prime_square_pairs+=1
                h=[pow(j,-1,p) for j in range(1,m+1)]
                total=common_degree(n,h,p)-(sum(h)%p==0)
                if not total:continue
                assert total>0
                singular+=1; found+=1
                # Recover exact orders by divisor subtraction of gcd degrees.
                exact={1:int(sum(h)%p==0)}
                for d in ds:
                    exact[d]=common_degree(d,h,p)-sum(v for t,v in exact.items() if d%t==0)
                    assert exact[d]>=0
                    if exact[d]:
                        f=next((j for j in range(1,m) if pow(p,j,d)==1),None)
                        assert f is not None and exact[d]%f==0
                        counts[d]+=1; order_checks+=1
                        if is_ps and d==n and m<=3:raise AssertionError((m,n,p))
                assert sum(exact[d] for d in ds)==total
            # Integer-only exact version of the norm-height bound; no log rounding.
            low=n//(m+1)+1
            for d,k in counts.items():
                if k:assert low**k<=B**phi(d),(m,n,d,k)
            if found>worst[0]:worst=(found,n)
        extrema.append((m,count,worst))
    print('pairs',pairs,'singular',singular,'positive order checks',order_checks,'prime-square pairs',prime_square_pairs)
    print('per band (m, pairs, (max singular count, degree))',extrema)


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=1201);ap.add_argument('--max-m',type=int,default=7);args=ap.parse_args()
    prime_set=set(primes_to(args.limit));audit(args.limit,args.max_m)
