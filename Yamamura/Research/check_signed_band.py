"""Finite controls for signed-band-concentration.md (Python 3.12, SymPy 1.14)."""

from fractions import Fraction
from math import gcd, isqrt

from sympy import factorint, n_order, primerange


def chi(p, t):
    u = pow(t % p, (p - 1) // 2, p)
    return -1 if u == p - 1 else u


def check_edge(p, r, s, order):
    # The exponent is odd, and its two other components are x and y.
    def idem(d):
        m = (p - 1) // d
        return m * pow(m, -1, d) % (p - 1)

    a, b, g = (pow(2, idem(i), p) for i in (2, r, s))
    assert n_order(b, p) == r and n_order(g, p) == order // r
    grid = [[chi(p, 3 * (1 + a * pow(b, x, p) * pow(g, y, p)))
             for y in range(s)] for x in range(r)]
    zeros = 0
    for n in range(1, p - 1, 2):
        v = grid[n % r][n % s]
        assert v == chi(p, 3 * (1 + pow(2, n, p)))
        if not v:
            assert n % r == 0
            zeros += 1
    # Computing all row inner products costs O(r^2 s), not O(r^2 s^2).
    energy = sum(sum(u*v for u, v in zip(row, other))**2
                 for row in grid for other in grid)
    excess = Fraction(energy, (r*s)**2) - Fraction(1, r) - Fraction(r, order)
    assert excess <= 0 or (excess * order)**2 <= 16 * p
    for c in range(1, 12):
        subset = [y for y in range(s) if (7*y + y*y + c) % 13 < c]
        moment = sum(sum(row[y] for y in subset)**2 for row in grid)
        assert moment**2 <= len(subset)**2 * energy
    return zeros


def tables():
    edges = comparisons = short = zero = 0
    # All p = 3 mod 4 in the common exponent-one band for [10000,11000].
    # Require a squarefree odd part with >=3 primes and at least two in D.
    for p in primerange(11000//3 + 1, 5001):
        if p % 4 != 3:
            continue
        N = (p - 1) // 2
        fac = factorint(N)
        if len(fac) < 3 or max(fac.values()) != 1:
            continue
        order = gcd(int(n_order(2, p)), N)
        if order <= isqrt(p) or len(factorint(order)) < 2:
            continue
        r = min(factorint(order))
        zero += check_edge(p, r, N//r, order)
        comparisons += N
        edges += 1
        short += (order < N)
    print("composite columns", edges, "proper order", short,
          "odd residues", comparisons, "zeros", zero)
    assert zero > 0 and 0 < short < edges


def alternatives():
    # Test every binary 3x4 table as an actual-label score vector by columns.
    # The other label is the negative. Keep the full mean as proxy, then
    # perturb by exactly +/-d. Both sides of the dichotomy must occur.
    d = Fraction(1, 12)
    counts = [0, 0]
    for mask in range(1 << 12):
        grid = [[2*((mask >> (4*i+j)) & 1)-1 for j in range(4)] for i in range(3)]
        f = [Fraction(sum(col), 3) for col in zip(*grid)]
        if sum(f) < 8*d*4:
            continue
        for sign in (-1, 1):
            sets = [[t for t in (-1, 1) if t*x+sign*d >= 3*d] for x in f]
            for cut in (0, 1):
                small = sum(1 in B and len(B) <= cut for B in sets)
                if small >= 2*d*4:
                    counts[0] += 1
                    continue
                long = [j for j, B in enumerate(sets) if len(B) > cut]
                assert len(long) >= 2*d*4
                high = sum(sum(Fraction(sum(sets[j])*row[j], len(sets[j]))
                               for j in long) >= d*len(long) for row in grid)
                assert high >= d*3
                counts[1] += 1
    assert all(counts)
    print("short-list and long-list cases", *counts)


if __name__ == "__main__":
    tables()
    alternatives()
