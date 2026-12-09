#!/usr/bin/env python3
"""Finite arithmetic check only; not a test of the analytic zero theorem."""
from math import isqrt


def primes(n):
    s = bytearray(b'\1') * (n+1)
    s[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if s[p]:
            s[p*p::p] = b'\0' * ((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]


def candidates(X):
    B = 3*X//2
    sf = bytearray(b'\1') * (B+1)
    for p in primes(isqrt(B)):
        sf[p*p::p*p] = b'\0' * (B//(p*p))
    ds = [d for d in range(5,B+1,4) if sf[d]]
    P = [p for p in primes(X) if 4*X < 5*p and 10*p < 9*X]
    init = len(ds)
    for p in P:
        ds = [d for d in ds if pow(d%p,(p-1)//2,p) != p-1]
        if not ds:
            break
    return init, len(P), ds


if __name__ == '__main__':
    for k in range(5,18):
        X = 2**k
        print(X, *candidates(X))
