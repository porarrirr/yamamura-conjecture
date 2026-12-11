#!/usr/bin/env python3
"""Replay the full scalar pencil and Frobenius corank independently (SymPy 1.14)."""
from math import gcd, isqrt, lcm

from sympy import Matrix, Poly, Symbol, primerange

X = Symbol("X")


def coefficients(n):
    L = lcm(*range(1, n + 1))
    return [L] + [L // j for j in range(1, n + 1)]


def pencil(n):
    """Characteristic polynomial of minus A on Z[X]/S_n, computed over Z."""
    a = coefficients(n)
    a[0] += a.pop()
    # X^(n-1) = -(1 + ... + X^(n-2)).
    tail = a.pop()
    a = [tail - x for x in a]
    cols = []
    for _ in a:
        cols.append(a)
        a = [-a[-1]] + [x - a[-1] for x in a[:-1]]
    return tuple(map(int, Matrix(cols).charpoly().all_coeffs()))


def direct(n, p):
    G = Poly.from_list([1] * n, X, modulus=p)
    A = Poly.from_list(coefficients(n)[::-1], X, modulus=p)
    V = G.gcd(A).degree()
    U = G.gcd(Poly(1 - X, X, modulus=p) * A).degree()
    return V, U


def small(n, p):
    """Deflate both Frobenius powers before taking the harmonic gcd."""
    a, m, e, b = 1, n, 1, n
    while m % p == 0:
        a, m = a * p, m // p
    while b >= p:
        e, b = e * p, b // p
    assert e >= a and 0 < b < p
    h = Poly.from_list([pow(j, -1, p) for j in range(b, 0, -1)] + [0],
                       X, modulus=p)
    one = h.eval(1) == 0
    k = Poly.from_list([1] * m, X, modulus=p).gcd(h).degree()
    v = a * k + (a - 1) * one
    return v, v + int(a > 1 and not one)


def strip_collision(value, collision):
    """Strip the complete collision-supported part without factoring."""
    value = abs(value)
    assert value
    while (common := gcd(value, collision)) > 1:
        value //= common
    return value


if __name__ == "__main__":
    n_checks = 0
    for n in (9, 25, 49, 81):
        C = pencil(n)
        collision = gcd(C[-1], C[-2])
        isolated = strip_collision(C[-1], collision)
        assert isolated > 0 and isqrt(isolated)**2 != isolated
        for p in primerange(3, 151):
            v, u = direct(n, p)
            multiplicity = next(i for i, coefficient in enumerate(reversed(C))
                                if coefficient % p)
            assert v == multiplicity
            assert bool(max(v, u) >= 2) == (collision % p == 0)
            if p <= n:
                assert small(n, p) == (v, u)
            n_checks += 1
        print(f"n={n}: gcd={collision}, isolated part nonsquare")
    ramified = 0
    for s in range(3, 42, 2):
        # Compare direct polynomial arithmetic and deflated formula at degree primes.
        for p in primerange(3, s + 1):
            if s % p:
                continue
            assert direct(s*s, p) == small(s*s, p)
            ramified += 1
    # Actual strict-Q3 positive degree-prime collision; nontrivial ramification.
    assert 6 * 8192 <= 4 * 13689 < 7 * 8192
    assert small(13689, 3) == (80, 80)
    print(f"exact pencil checks: {n_checks}; separate ramified checks: {ramified}")
    print("strict-Q3 n=117²: degree prime 3, both coranks 80")
