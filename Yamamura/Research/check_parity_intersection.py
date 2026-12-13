"""Exact parity intersection by gcd refinement, without factoring R or X."""
from itertools import combinations
from math import gcd, prod


def parity_intersection(R, X):
    assert R > 0 and X > 0
    basis = {}

    def add(b, u, v):
        if b > 1:
            U, V = basis.get(b, (0, 0))
            basis[b] = (U + u, V + v)

    add(R, 1, 0)
    add(X, 0, 1)
    while True:
        pair = next(((a, b, g) for a, b in combinations(basis, 2)
                     if (g := gcd(a, b)) > 1), None)
        if pair is None:
            break
        a, b, g = pair
        u, v = basis.pop(a)
        w, z = basis.pop(b)
        add(a // g, u, v)
        add(b // g, w, z)
        add(g, u + w, v + z)
    return prod(b for b, (u, v) in basis.items() if u % 2 and v % 2)


def odd_primes(m):
    result = set()
    for p in range(2, m + 1):
        while m % p == 0:
            m //= p
            result.symmetric_difference_update({p})
        if m == 1:
            break
    return result


if __name__ == '__main__':
    odd = {n: odd_primes(n) for n in range(1, 257)}
    for R in odd:
        for X in odd:
            C = parity_intersection(R, X)
            assert R % C == X % C == 0
            assert odd[C] == odd[R] & odd[X]
            assert odd[R // C] == odd[R] - odd[X]
    print('65,536 exhaustive parity intersections pass')
    for p in [1606081, 7018441]:
        assert parity_intersection(p, p**2) == 1
        assert gcd(p, p**2) == p
