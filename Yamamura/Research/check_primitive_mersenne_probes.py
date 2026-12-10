#!/usr/bin/env python3
"""Replay the six new Mersenne detector rows and strict-Q3 interval counts.

Standard library only. This certifies the finite data, not existence of an
admissible-band prime for every fixed degree.
"""
from math import isqrt

from check_band_two_probe_coverage import CORE, EXTRA, brute, sweep

ROWS = [(7, 3), (31, 5), (127, 7), (79, 39), (103, 51), (151, 15)]
ANCHORS = [(79, 39, 117, 2), (103, 51, 15683673, 7), (151, 15, 225, 2)]


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def actual_order(p):
    x = 2 % p
    for k in range(1, p):
        if x == 1:
            return k
        x = (2 * x) % p
    raise AssertionError(p)


def cyclotomic_at_two(D):
    # Divide the integer Mersenne product into disjoint cyclotomic levels.
    values = {}
    for d in range(1, D + 1):
        if D % d:
            continue
        z = 2**d - 1
        for j, a in values.items():
            if d % j == 0:
                assert z % a == 0
                z //= a
        values[d] = z
    return values[D]


def hit(p, d, s):
    if s % d:
        return False
    n = s * s
    pe = p
    while pe * p <= n:
        pe *= p
    return 2 * pe <= n < 3 * pe


def main():
    rows = CORE + EXTRA + ROWS
    for p, d in ROWS:
        assert is_prime(p) and actual_order(p) == d
        assert cyclotomic_at_two(d) % p == 0
        residue = (2 * pow(3, -1, p)) % p
        assert pow(residue, (p-1)//2, p) == p-1
        assert all((j*j) % p != residue for j in range(p))
    assert cyclotomic_at_two(21) == 7*337
    assert actual_order(7) == 3 and actual_order(337) == 21
    assert pow(3, 3, 7) == 6 and pow(3, 168, 337) == 1
    for p, d, s, e in ANCHORS:
        n = s*s
        B = 1 << (n.bit_length() - 1)
        assert s % d == 0 and 6*B < 4*n < 7*B and 2*p**e <= n < 3*p**e
        assert not any(hit(q, a, s) for q, a in CORE + EXTRA)
    q = 1279
    n, M = q*q, (1 << q) - 1
    B = 1 << (n.bit_length() - 1)
    assert is_prime(q) and 6*B < 4*n < 7*B and 2*M > n
    j = 4
    for _ in range(q-2):
        j = (j*j-2) % M
    assert j == 0
    assert 2*89**3 <= n < 3*89**3 and n % 88 == 9 and n % 89 != 0
    z = ((pow(-2,n,89)-1) * pow(-3,-1,89)) % 89
    assert z == 82 and pow(z,44,89) == 88
    for c in [100, 1234, 11037, 41013, 123457]:
        assert sweep(c, rows) == brute(c, rows)
    cap = 2**32 - 1
    old = sweep(cap, CORE + EXTRA)
    prime_only = sweep(cap, CORE + EXTRA + ROWS[:3])
    total = sweep(cap, rows)
    assert old == (508757495, 141195878, 3764148)
    assert prime_only == (508757495, 156444117, 6238302)
    assert total == (508757495, 157778065, 6254026)
    print(f"strict Q3 degrees: {total[0]:,}")
    print(f"21-detector union: {total[1]:,} ({100*total[1]/total[0]:.8f}%)")
    print(f"individual ramified success: {total[2]:,}")
    print(f"added by six rows: {total[1]-old[1]:,}; composite orders add {total[1]-prime_only[1]:,}")
    print("six exact orders, six Euler rows, three anchors and five brute-force controls PASS")


if __name__ == "__main__":
    main()
