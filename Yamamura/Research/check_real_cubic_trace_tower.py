#!/usr/bin/env python3
"""Exact guard-prime controls for the real 3-power cyclotomic norm tower."""
import argparse
from math import isqrt
from pathlib import Path
from random import Random
from time import perf_counter
from struct import Struct

from flint import fmpz_mod_poly_ctx

RAW = Struct(">i")


def isprime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def direct_norm(a, p):
    d = len(a)
    assert isprime(p) and (p-1)%d==0
    r = next(x for t in range(2,p)
             if pow((x:=pow(t,(p-1)//d,p)),d//3,p)!=1)
    norm = 1
    for i in range(1,d):
        if i%3==0:
            continue
        x,v=pow(r,i,p),0
        for c in reversed(a):
            v=(v*x+c)%p
        norm=(norm*v)%p
    return norm


def quadratic_fold_balanced(reduced, R, G):
    """Balanced evaluation using three products for a pair multiplication."""
    def mul(left,right):
        a,b=left
        c,d=right
        if b.is_zero():
            return a.mul_mod(c,G),a.mul_mod(d,G)
        if d.is_zero():
            return a.mul_mod(c,G),b.mul_mod(c,G)
        ac=a.mul_mod(c,G)
        bd=b.mul_mod(d,G)
        cross=(a+b).mul_mod(c+d,G)-ac-bd
        return ac-bd,(cross+bd.left_shift(1))%G

    cache={0:(R(1),R([])),1:(R([]),R(1))}

    def power(n):
        if n not in cache:
            z=power(n//2)
            a,b=mul(z,z)
            cache[n]=(-b,(a+b.left_shift(1))%G) if n%2 else (a,b)
        return cache[n]

    def value(l,r):
        if r-l==1:
            return R(reduced[l]),R([])
        mid=(l+r)//2
        a,b=value(l,mid)
        c,d=mul(power(mid-l),value(mid,r))
        return a+c,b+d

    return value(0,len(reduced))


def trace_norm(a, m, check_coordinates=True, profile=None, balanced=False):
    t0=perf_counter()
    R=fmpz_mod_poly_ctx(m)
    x=R.gen()
    t=x**3-3*x
    tower=[x+1]
    d=3
    while d<len(a):
        tower.append(tower[-1].compose(t))
        d*=3
    if d!=len(a):
        raise ValueError("conductor must be a positive power of 3")
    G=tower[-1]
    h=d//3
    # First use X^(2h) = -X^h-1, making this Horner fold one third shorter.
    reduced=[a[j]-a[2*h+j%h] for j in range(2*h)]
    if balanced:
        P,Q=quadratic_fold_balanced(reduced,R,G)
    else:
        P,Q=R([]),R([])
        for c in reversed(reduced):
            P,Q=R([c])-Q,(P+Q.left_shift(1))%G
    D=(P.mul_mod(P,G)+P.mul_mod(Q,G).left_shift(1)+Q.mul_mod(Q,G))%G
    t1=perf_counter()
    for G in reversed(tower[:-1]):
        q=D
        coeff=[[],[],[]]
        while not q.is_zero():
            q,r=q.divmod(t)
            for i in range(3):
                coeff[i].append(int(r[i]))
        A,B,C=map(R,coeff)
        if check_coordinates:
            assert D==A.compose(t)+x*B.compose(t)+(x*x)*C.compose(t)
        B2=B.mul_mod(B,G)
        S=A+3*C
        a3=A.mul_mod(S.mul_mod(S,G)-3*B2,G)
        b3=B.mul_mod(B2-3*C.mul_mod(A+C,G),G)
        c3=C.mul_mod(C,G).mul_mod(C,G)
        D=(a3+b3.left_shift(1)+c3.left_shift(2))%G
    if D.degree()>0:
        raise ArithmeticError("real norm did not descend to a scalar")
    if profile is not None:
        profile["fold_and_product"]=t1-t0
        profile["cubic_descent"]=perf_counter()-t1
    return int(D[0])


def complex_norm(a, m):
    R=fmpz_mod_poly_ctx(m)
    x=R.gen()
    h=len(a)//3
    f=R([(a[j]-a[2*h+j%h])%m for j in range(2*h)])
    while h>1:
        h//=3
        G=x**(2*h)+x**h+1
        A,B,C=(R([int(f[i]) for i in range(j,6*h,3)]) for j in range(3))
        def cube(t):
            return t.mul_mod(t,G).mul_mod(t,G)
        f=(cube(A)+cube(B).left_shift(1)+cube(C).left_shift(2)
           -3*A.mul_mod(B,G).mul_mod(C,G).left_shift(1))%G
    a,b=int(f[0]),int(f[1])
    return (a*a-a*b+b*b)%m


def benchmark(bits):
    if not 64<=bits<=1_000_000:
        raise ValueError("synthetic benchmark limited to 1,000,000 bits")
    m=2**bits-165
    rng=Random(24381)
    values=[rng.getrandbits(bits)%m for _ in range(81)]
    a=perf_counter()
    prof={}
    r=trace_norm(values,m,False,prof)
    b=perf_counter()
    pr2={}
    u=trace_norm(values,m,False,pr2,True)
    c=perf_counter()
    v=complex_norm(values,m)
    d=perf_counter()
    assert r==u==v
    print(f"conductor=81 modulus_bits={bits} Horner real={b-a:.3f}s balanced real={c-b:.3f}s complex={d-c:.3f}s equal; phases={prof}, {pr2}")

def read_fold(path, p):
    with Path(path).open("rb") as f:
        if f.readline()!=b"YAMARAM 26040609 243\n":
            raise ValueError("wrong fold header")
        a=[]
        for _ in range(243):
            b=f.read(4)
            if len(b)!=4:
                raise ValueError("short fold coefficient header")
            (n,)=RAW.unpack(b)
            if not 0<=n<100_000_000:
                raise ValueError("invalid coefficient length")
            payload=f.read(n)
            if len(payload)!=n:
                raise ValueError("short fold coefficient payload")
            a.append(int.from_bytes(payload,"big")%p)
        if f.read(1):
            raise ValueError("unexpected fold suffix")
    return a


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fold",help="optional exact 243-fold, tested only at small independent guard primes")
    p.add_argument("--benchmark-bits",type=int)
    args=p.parse_args()
    if args.benchmark_bits is not None:
        benchmark(args.benchmark_bits)
        return
    rng=Random(243)
    checks=0
    for d in (3,9,27,81,243):
        p=d+1
        while not isprime(p):
            p+=d
        q=p+d
        while not isprime(q):
            q+=d
        for _ in range(12):
            a=[rng.randrange(-3*q,3*q) for _ in range(d)]
            v=trace_norm(a,p*q)
            assert v==trace_norm(a,p*q,balanced=True)==complex_norm(a,p*q)
            assert v%p==direct_norm(a,p) and v%q==direct_norm(a,q)
            checks+=2
    print(f"{checks} direct root-product controls over composite coefficient rings PASS")
    if args.fold:
        for p in (26047171,26049601,26053003):
            a=read_fold(args.fold,p)
            real=trace_norm(a,p)
            assert real==trace_norm(a,p,balanced=True)==direct_norm(a,p)
            print(f"pinned fold guard prime {p}: real and direct norm match")


if __name__=="__main__":
    main()
