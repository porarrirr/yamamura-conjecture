#!/usr/bin/env python3
"""Root-of-unity finite log, with direct integer controls."""
from math import gcd, isqrt
from sympy import primitive_root, isprime


def direct(n,x,m):
    t=1
    u=1
    p=isqrt(m)
    prime_square=(p*p==m)
    if prime_square:
        assert p>n
    for j in range(1,n+1):
        t=t*x%m
        u=(u+t*pow(j,-1,m))%m
    return u


def filtered(p,c,x,ws):
    m=p*p
    S=sum(pow(1-x*w,p,m) for w in ws)%m
    B=(c-S)%m
    assert not B%p
    return (1+B//p)%p


def lift_setup(n,p):
    c,rem=divmod(p-1,n)
    assert not rem and isprime(p)
    assert c%2==0 and c*n==p-1
    m=p*p
    g=pow(int(primitive_root(p)),p,m)
    w=pow(g,n,m)
    ws=[pow(w,j,m) for j in range(c)]
    assert len(set(ws))==c and pow(w,c,m)==1
    return c,g,ws


def packet_certificate(q,p,expected,complete=True):
    n=q*q
    c,g,ws=lift_setup(n,p)
    m=p*p
    step=pow(g,c,m)
    s=g
    r=step
    a,b=[],[]
    R=1
    for j in range(1,n):
        v=filtered(p,c,s,ws)
        if not v:
            if j%q==0:a.append(r%p)
            else:b.append(r%p)
            assert direct(n,r,p)==0
            if r%p==expected:
                u=direct(n,r,m)
                assert u%p==0 and u!=0
                depthunit=u//p
        else:
            R=R*v%p
        s=s*g%m
        r=r*step%m
    assert pow(r,n,m)==1 and r==1
    if complete:
        assert len(a)+len(b)==1 and (a+b)[0]==expected
    print(f"q={q}, p={p}, c={c}, lower={a}, upper={b}, R={R}, depth-one unit={depthunit}, angular={depthunit*R%p}")
    return R,depthunit


def small():
    tests=0
    # Include cases in which c is divisible by q; use a full-generator
    # preimage, not one artificially restricted to the n-th roots.
    for n,p in ((5,11),(7,29),(9,19),(25,101),(25,751),(49,197),(49,883)):
        c,g,ws=lift_setup(n,p)
        m=p*p
        s=g
        r=pow(g,c,m)
        for j in range(1,n+1):
            assert filtered(p,c,s,ws)==direct(n,r,p)
            s=s*g%m
            r=r*pow(g,c,m)%m
            tests+=1
    print(tests,"direct finite logarithm controls")


if __name__=="__main__":
    small()
    known=packet_certificate(5,751,80)
    packet_certificate(79,137303,66228)
    packet_certificate(167,278891,157808)
    n=229**2
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    packet_certificate(229,524411,150216)
