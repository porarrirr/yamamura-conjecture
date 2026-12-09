#!/usr/bin/env python3
"""Independent arithmetic controls for the two 11-adic bands and dyadic cut."""
from math import isqrt

P = 11


def power_sum(z, n):
    # Binary exponentiation of affine maps, no division, including z=1.
    a, b, x, y = 1, 0, z % P, 1
    while n:
        if n & 1:
            a, b = a * x % P, (a * y + b) % P
        x, y = x*x % P, y*(x+1) % P
        n //= 2
    return b


def normalized_residue(n, m):
    # Roots of the original monic band directly in F_11.
    roots = {2: [9], 3: [1, 3]}[m]
    z = n % P
    for a in roots:
        z = z * power_sum(a, n) % P
    return z


def verify(e):
    q = 11**e
    m = 1 << (q.bit_length()-1)
    k = m.bit_length()-1
    L, k = (6*m, k+2) if 10*m <= 6*q else (max(2*q, 3*m), k+1)
    r = isqrt(q)
    s = 110*(isqrt(L)//110+1)+7
    last = r//55000
    for j in {0, last//2, last}:
        root = s+110*j
        n = root**2
        assert root % 110 == 7 and L <= n and 20*(n-L) <= q
        assert 2*q <= n < 4*q and 6*2**k <= 4*n < 7*2**k
        assert n//q in (2, 3)
        r0 = normalized_residue(n, n//q)
        assert pow(r0, 5, P) == P-1
    return s, k, last+1


if __name__ == "__main__":
    for m in (2, 3):
        squares = {x*x % P for x in range(P)}
        for s in range(1, 110, 2):
            # the arithmetic residue itself makes sense outside the band
            n = s*s
            test = normalized_residue(n, m) not in squares
            assert test == (s%11 != 0 and s%5 in (2, 3))
    e8 = verify(8)
    for e in range(8,257):
        verify(e)
    print("110 residue checks and 249 scale checks passed; e=8:", e8)
