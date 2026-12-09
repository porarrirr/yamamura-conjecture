#!/usr/bin/env python3
"""Exact finite controls for the local third-band parity and CRT lemmas."""
from math import gcd, isqrt


def jacobi(a, b):
    assert b > 0 and b % 2
    a %= b
    z = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                z = -z
        a, b = b, a
        if a % 4 == b % 4 == 3:
            z = -z
        a %= b
    return z if b == 1 else 0


def trace(k):
    a, b = 2, -3
    for _ in range(k):
        a, b = b, -3*b-12*a
    return a


def seed(r, branch):
    if branch == 1:
        assert r >= 11
        k = r-4
        return 33*(6**k+2**k-trace(k))
    k = r+4
    return 33*(6**k+3**8*2**k-3**4*trace(k))


def candidate(r, s):
    assert (s*s+r) % 4 == 0
    return (s*s+r)//4


def available(r, branch):
    return r % 13 != 0 or r % 3 != (2 if branch == 1 else 0)


def isprime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def finite_check():
    primes = [p for p in range(2, 252) if isprime(p)]
    pairs = progressions = 0
    for r in range(3, 1028, 8):
        possible = {jacobi(-39, candidate(r,s)) for s in range(1,78,2)}
        for branch in (-1, 1):
            assert (branch in possible) == available(r, branch)
            if not available(r,branch) or (r,branch) == (3,1):
                continue
            D = seed(r,branch)
            assert D > 0 and D % 8 == 7
            M = 429*D
            n0 = 2*isqrt(r)+1
            s = next(x for x in range(n0,n0+20000,2)
                     if gcd(candidate(r,x),2*M) == 1
                     and jacobi(-39,candidate(r,x)) == branch)
            p = candidate(r,s)
            q = candidate(r,s+4*M)
            assert q - p == 2*M*s+4*M*M
            assert p % M == q % M and (q-p) % 4 == 2
            assert jacobi(-39,q) == branch and jacobi(D,q) == -jacobi(D,p)
            a = s if jacobi(D,p) == -1 else s+4*M
            values = [candidate(r,a+8*M*t) for t in (0,1,2,17)]
            assert all(jacobi(-39,v) == branch and jacobi(D,v) == -1 for v in values)
            assert all(v % (4*M) == values[0] % (4*M) for v in values)
            assert all(any(v%ell for v in values[:3]) for ell in primes)
            pairs += 1
            progressions += len(values)
    print("parity pairs",pairs,"progression values",progressions,"no-fixed-prime controls",pairs*len(primes))


if __name__ == "__main__":
    finite_check()
