#!/usr/bin/env python3
"""Exact CRT illustration: growing probes from a finite quotient pool fail."""
from math import isqrt, lcm


def prime(n):
    return n > 1 and all(n % k for k in range(2,isqrt(n)+1))


def crt(r,B,a,q):
    return r+B*((a-r)*pow(B,-1,q) % q), B*q


def main():
    quotients = [5,13,17,25,29,37]
    L = lcm(*quotients)
    a = next(x for x in range(L) if (x*x+1) % L == 0)
    r,B = crt(1,2,a,L)
    conditions = []
    for M in quotients:
        for t in range(1,M):
            if t % 4 != 1 or not (2*t<M<=3*t):
                continue
            q=3
            while True:
                if prime(q) and B*t*M % q:
                    root=next((a for a in range(q) if (t*(a*a+1)+M)%q==0),None)
                    if root is not None:
                        break
                q += 2
            r,B=crt(r,B,root,q)
            conditions.append((M,t,q))
    for j in range(2,1000):
        lo = 5*2**j
        hi = 21*2**(j-2)
        s = lo+(r-lo)%B
        if s <= hi and s > max(4*max(quotients)+5,max(q*M for M,t,q in conditions)):
            break
    else:
        raise AssertionError("failed to find a Q3 square")
    n=s*s
    assert 6*2**(2*j+4) < 4*n < 7*2**(2*j+4)
    assert all((n+1)%(2*M)==0 for M in quotients)
    for M,t,q in conditions:
        d=(n+1)//(2*M)
        p=2*d*t+1
        assert d >= 5 and M <= 4*d and d%4 == 1
        assert p > q and p%q==0 and p%8==3
    print(f"CRT class {r} mod {B}; strict-Q3 root {s}; {len(conditions)} forced composite probes")
    print(conditions)


if __name__ == "__main__":
    main()
