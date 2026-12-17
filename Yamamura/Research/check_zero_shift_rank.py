"""Finite test of the zero shift and divisor products. Python 3.12 stdlib."""

from itertools import combinations
from math import gcd, isqrt, prod


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def rows(n, primes):
    """All tests with active odd order q*r in the chosen prime set."""
    for q, r in combinations(primes, 2):
        d = q*r
        p = 8*d + 1
        if p % 3 != 2 or not prime(p) or pow(2, 2*d, p) != p-1:
            continue
        if pow(2, 4*q, p) == 1 or pow(2, 4*r, p) == 1:
            continue
        e, z = 1, p
        while 2*p*z <= n:
            e += 1
            z *= p
        if 2*z <= n < 3*z:
            yield p, q, r, e


def bit(p, s):
    a = pow(3 * (1 + pow(2, s, p)), (p-1)//2, p)
    assert a in (1, p-1)
    return int(a == p-1)


def isolate(n, primes, row, layer):
    """Find a rectangle of four actual divisors with odd sign parity."""
    p, q, r, _ = row
    h = n // (q*r)**2
    assert h * (q*r)**2 == n and gcd(h, q*r) == 1
    # Each u below is the product of just two additional primes.
    table = {}
    for x, y in combinations(primes, 2):
        u = x*y
        if x in (q, r) or y in (q, r) or u % 4 != 1:
            continue
        assert h % u == 0
        table.setdefault(u % q, {})[u % r] = u
    for i, j in combinations(sorted(table), 2):
        for a, b in combinations(sorted(table[i].keys() & table[j].keys()), 2):
            us = [table[ii][jj] for ii in (i, j) for jj in (a, b)]
            lengths = [h//u for u in us]
            assert all(s > 1 and n % s == 0 and s % 4 == 1 for s in lengths)
            if sum(layer(p, s) for s in lengths) % 2 == 1:
                return lengths
    raise AssertionError(row)


def main():
    primes = [q for q in range(5, 800) if prime(q)]
    M = prod(primes)
    X = 319 << 4096
    # R = 1+k*2^1507, R = 2 mod M, k odd. Use offset eight
    # in this progression from the first k with M*R >= X.
    T = 1 << 1507
    k = pow(T, -1, M)
    if k % 2 == 0:
        k += M
    stride = 2*M*M*T
    k += 2*M * ((X - M - k*M*T + stride-1)//stride + 8)
    R = 1+k*T
    assert 0 < k < T and k % 2 == 1 and R % M == 2
    # Every prime factor of R is 1 mod T by the order of 3.
    assert pow(3, (R-1)//2, R) == R-1 and T*T > R
    assert R.bit_length() == 3012
    m = M*R
    n = m*m
    assert m-9*stride < X <= m-8*stride and 100*m <= 101*X
    assert m % 2 == 1 and m % 3 == 2 and n >> (n.bit_length()-3) == 6
    selected = sorted(rows(n, primes))
    assert len(selected) == 12
    assert all(bit(p, n) == 1 for p, *_ in selected)
    print("prime factors required", len(primes), "degree bits", n.bit_length())
    print("p, q, r, e", selected)
    def upper(p, s):
        assert s % (R*R) == 0
        return bit(p, s) ^ bit(p, s//R)

    for layer in (bit, upper):
        lengths = set()
        for j, row in enumerate(selected):
            box = isolate(n, primes, row, layer)
            lengths.update(box)
            column = [sum(layer(p, s) for s in box) % 2 for p, *_ in selected]
            assert column == [int(i == j) for i in range(len(selected))]
        print(layer.__name__, "lengths", len(lengths), "identity dimension", len(selected))


if __name__ == "__main__":
    main()
