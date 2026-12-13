#!/usr/bin/env python3
"""Exact controls for actual Band-3 words and a CRT upper-factor surrogate."""
from math import gcd, isqrt
from flint import fmpz
from sympy import primerange

def char(a,p):
    s=pow(a%p,(p-1)//2,p)
    return -1 if s==p-1 else s

def band3_primes(n):
    result=set(primerange(n//4+1,n//3+1))
    for p in primerange(5,isqrt(n)+1):
        ppower=p*p
        while ppower<=n//p:
            ppower*=p
        if n//ppower==3:
            result.add(p)
    return sorted(result)

def band_factors(q,p):
    # Quadratic algebra with root r^2 = trace*r - 3; keep both norm factors.
    trace=-3*pow(2,-1,p)%p
    def add(a,b):
        return ((a[0]+b[0])%p,(a[1]+b[1])%p)
    def mul(a,b):
        x,y=a
        z,w=b
        return ((x*z-3*y*w)%p,(x*w+y*z+trace*y*w)%p)
    def psum(x,k):
        P,S=(1,0),(0,0)
        Q,T=x,(1,0)
        while k:
            if k&1:
                S=add(S,mul(P,T))
                P=mul(P,Q)
            T=add(T,mul(Q,T))
            Q=mul(Q,Q)
            k//=2
        return P,S
    def norm(pair):
        x,y=pair
        return (x*x+trace*x*y+3*y*y)%p
    rq,lo=psum((0,1),q)
    _,hi=psum(rq,q)
    return (pow(2,q-1,p)*norm(lo)%p,pow(2,q*q-q,p)*norm(hi)%p)

def actual_rows(q, residues):
    n=q*q
    m=1<<(n.bit_length()-1)
    assert 6*m<=4*n<7*m
    rows=[(p,*(char(x,p) for x in band_factors(q,p)))
          for p in band3_primes(n) if p%q in residues]
    assert rows and all(a==b and a!=0 for _,a,b in rows)
    others=[p for p in band3_primes(n)
            if p%q not in residues and char(prod2(band_factors(q,p)),p)==-1]
    assert others
    print(q, "selected rows:",rows, "negative outside selected classes:",len(others))

def prod2(pair):
    return pair[0]*pair[1]

def U(n):
    a,b=2,-3
    for _ in range(n):
        a,b=b,-3*b-12*a
    numerator=2**n+6**n-a
    assert numerator%11==0
    return numerator//11

def crt(a,m,b,p):
    assert gcd(m,p)==1
    return a+m*((b-a)*pow(m,-1,p)%p),m*p

def reduced_form(prime):
    b=int(fmpz(-39).sqrtmod(fmpz(prime)))
    if b%2==0:
        b+=prime
    a,c=prime,(b*b+39)//(4*prime)
    assert b*b-4*a*c==-39
    while True:
        k=(a-b)//(2*a)
        b,c=b+2*a*k,c+b*k+a*k*k
        if c>=a:
            if b<0 and (abs(b)==a or a==c):
                b=-b
            assert b*b-4*a*c==-39
            return a,b,c
        a,b,c=c,-b,a

def prime_in_class(start,a,m,predicate=lambda p: True):
    value=start+(a-start)%m
    while True:
        f=fmpz(value)
        if f.is_probable_prime() and f.is_prime() and predicate(value):
            return value
        value+=m

def fake(q=29):
    n=q*q
    L,R=U(q),U(n)
    V,rem=divmod(R,L)
    assert rem==0 and V%8==1 and V%n==1 and V%3==1
    fixed=32*q**3
    a,mod=crt(V%fixed,fixed,1,39)
    primes=band3_primes(n)
    signs={}
    for p in primes:
        h,j=band_factors(q,p)
        assert (h,j)==(L%p,V%p)
        signs[p]=char(h*j,p)
        if p==13:
            assert char(h,p)==1 and char(j,p)==1
            continue
        desired=char(h,p) or 1
        b=next(i for i in range(1,p) if char(i,p)==desired)
        a,mod=crt(a,mod,b,p)
    assert gcd(a,mod)==1
    # Exercise the nonprincipal even class, hence the companion-square correction.
    mark=prime_in_class(n+1,a,mod,lambda p: reduced_form(p)==(3,3,4))
    assert q*(q-1)//2%2==0
    mclass,mmod=crt(1,fixed,2,39)
    m=prime_in_class(isqrt(V//mark)+1,mclass,mmod)
    assert reduced_form(mark)==(3,3,4) and reduced_form(m) in ((2,1,5),(2,-1,5))
    W=mark*m*m
    assert W%fixed==V%fixed and mark>n and m>n
    assert all(char(L*W,p)==(0 if L%p==0 else 1) for p in primes)
    assert 1000*abs(V-W)<V
    negative=sum(s==-1 for s in signs.values())
    assert negative
    print(q,"actual negative Band-3 primes:",negative,"of",len(primes))
    print("surrogate marker =",mark,"; compensating prime decimal digits:",len(str(m)),
          "; reduced forms",reduced_form(mark),reduced_form(m),
          "; all nonzero signs positive; relative error < 1/1000")

if __name__=="__main__":
    actual_rows(449,{1})
    actual_rows(463,{1,462})
    fake()
