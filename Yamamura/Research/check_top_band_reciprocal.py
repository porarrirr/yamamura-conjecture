#!/usr/bin/env python3
"""Exact check of the full harmonic band trace-resultant factorization."""
from math import isqrt


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def rem(a, b, p):
    a = list(a)
    ib = pow(b[-1], -1, p)
    while len(a) >= len(b):
        d = len(a)-len(b)
        c = a[-1]*ib % p
        for j,x in enumerate(b):
            a[j+d] = (a[j+d]-c*x) % p
        trim(a)
    return a


def resultant(a, b, p):
    u = 1
    while True:
        if not b:
            return 0
        m, n = len(a)-1, len(b)-1
        if n == 0:
            return u*pow(b[0],m,p)%p
        r = rem(a,b,p)
        if not r:
            return 0
        if m*n%2:
            u = -u
        u = u*pow(b[-1],m-(len(r)-1),p)%p
        a,b = b,r


def add(a,b,p):
    r = [0]*max(len(a),len(b))
    for j,x in enumerate(a): r[j] += x
    for j,x in enumerate(b): r[j] += x
    return trim([x%p for x in r])


def scale(a,b,p):
    return trim([b*x%p for x in a])


def trace(a,p):
    assert a == a[::-1] and len(a)%2 == 1
    h = len(a)//2
    acc = [a[h]]
    d0, d1 = [2], [0,1]
    for j in range(1,h+1):
        acc = add(acc,scale(d1,a[h+j],p),p)
        d0,d1 = d1,add([0]+d1,scale(d0,-1,p),p)
    return acc


def top(p):
    return [(p-1)*pow(j,-1,p)%p for j in range(1,p)]


def run():
    cases = zeros = wild = 0
    for p in range(3,98,2):
        if any(p%r==0 for r in range(2,isqrt(p)+1)): continue
        h = top(p)
        assert h == scale(h[::-1],-1,p) and sum(h)%p==0
        # Synthetic division by X-1, independently of Euclidean resultant.
        q = [sum(h[i+1:])%p for i in range(p-2)]
        assert q[-1]==1
        assert add([0]+q,scale(q,-1,p),p)==h
        c = trace(q,p)
        for n in range(1,164,2):
            g=[1]*n
            actual = resultant(h,g,p)
            smaller = resultant(trace(g,p),c,p)
            assert actual==n*smaller*smaller%p, (p,n,actual,smaller)
            cases += 1
            zeros += actual==0
            wild += n%p==0
    print(f"{cases} exact resultant vs half-degree trace checks; {zeros} zeros, {wild} ramified")

if __name__=='__main__':
    run()
