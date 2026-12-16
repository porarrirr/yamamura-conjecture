"""Exact cyclotomic checks for the band-vertex obstruction. Standard library."""

from itertools import combinations
from math import isqrt, lcm


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % a for a in range(2, isqrt(p) + 1))]


def maximal_power(p, n):
    k = p
    while k * p <= n:
        k *= p
    return k


def terms(k, n):
    m = n // k
    scale = lcm(*range(1, m + 1))
    return [(k * j, scale // j) for j in range(1, m + 1)]


def check(q):
    n = q * q
    bands = {p: maximal_power(p, n) for p in primes(n)}
    total = exceptional = stationary = 0
    for p, r in combinations(bands, 2):
        k, h = bands[p], bands[r]
        products = [(a, b, x * y) for a, x in terms(k, n)
                    for b, y in terms(h, n)]

        def same(u, v):
            # Compare the ratio at zeta^u and zeta^v. The cyclic coefficient
            # array is zero at zeta iff constant on each class modulo q.
            coeff = [0] * n
            for a, b, c in products:
                coeff[(a * u + b * v) % n] += c
                coeff[(a * v + b * u) % n] -= c
            return coeff[q:] == coeff[:-q]

        stabilizer = [u for u in range(1, n) if u % q and same(1, u)]
        assert not any(same(1, q * j) for j in range(1, q))
        special = 2 * min(k, h) > n and (k - h) % q == 0
        assert stabilizer == (list(range(1, n, q)) if special else [1])
        total += 1
        exceptional += special
        stationary += n in (k, h)
    print(q, len(bands), total, stationary, exceptional)


if __name__ == "__main__":
    print("q bands pairs involving_q repeated_upper")
    for q in primes(19)[1:]:
        check(q)
