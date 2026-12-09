#!/usr/bin/env python3
"""Exact leading-digit-one prime-square sieve; no global proof by search."""
from math import isqrt
from argparse import ArgumentParser


def primes_upto(m):
    sieve = bytearray(b'\x01') * (m + 1)
    sieve[:2] = b'\x00' * min(2, m + 1)
    for p in range(2, isqrt(m) + 1):
        if sieve[p]:
            sieve[p*p:m+1:p] = b'\x00' * ((m-p*p)//p+1)
    return [p for p in range(3, m+1, 2) if sieve[p]]


def witness(n, p):
    assert n % 4 == 1 and p*p <= n < 2*p*p
    d, a = n, 0
    while d % p == 0:
        d //= p
        a += 1
    return a % 2 == 1 or pow(d % p, (p-1)//2, p) == p-1


def scan(limit):
    primes = primes_upto(isqrt(limit))
    n0 = 5
    squares = nonsquares = 0
    misses = []
    last_miss = None
    blocks = 0
    trials = 0
    while n0 <= limit:
        hi = min(limit, (4*n0)//3)
        ps = [p for p in primes if p*p <= n0 and 2*p*p > hi]
        for n in range(n0 + (1-n0)%4, hi+1, 4):
            sq = isqrt(n)**2 == n
            if sq:
                squares += 1
            else:
                nonsquares += 1
            found = False
            for p in ps:
                trials += 1
                if witness(n,p):
                    found = True
                    break
            if sq:
                assert not found, (n,p)
            elif not found:
                misses.append(n)
                last_miss = n
        blocks += 1
        n0 = hi+1
    print(dict(limit=limit, blocks=blocks, squares=squares, nonsquares=nonsquares,
               nonsquare_misses=len(misses), last_nonsquare_miss=last_miss,
               first_misses=misses[:30], trials=trials))


def check():
    # Direct full-degree modular resultants; independent coefficient reduction.
    from sympy import Poly, Symbol, GF
    x = Symbol('x')
    count = witnesses = 0
    for p in primes_upto(13):
        for n in range(p*p+(1-p*p)%4, 2*p*p, 4):
            if n > 150:
                continue
            coeff = {(0,): p*p % p}
            for k in range(1, n+1):
                v, u = 0, k
                while u % p == 0:
                    v += 1
                    u //= p
                coeff[k,] = pow(p, 2-v, p)*pow(u, -1, p)%p
            B = Poly.from_dict(coeff, x, domain=GF(p))
            G = Poly.from_list([1]*n, x, domain=GF(p))
            r = int(G.resultant(B)) % p
            assert r == 1, (p,n,r)
            count += 1
            witnesses += witness(n,p)
    print('full_degree_modular_resultants=', count, 'witnesses=', witnesses)


if __name__ == '__main__':
    ap = ArgumentParser()
    ap.add_argument('--limit', type=int, default=10_000_000)
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    if args.check:
        check()
    else:
        scan(args.limit)
