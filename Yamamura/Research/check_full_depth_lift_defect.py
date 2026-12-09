#!/usr/bin/env python3
"""Exact controls for the one-row, all-depth archimedean majorant."""
from functools import cache
from math import factorial, gcd, isqrt, lcm, prod

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, n_order, primerange

x = Symbol("x")


def vp(a, p):
    assert a
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e


@cache
def phi(d):
    return Poly(cyclotomic_poly(d, x), x)


@cache
def rad(n):
    return prod(factorint(n))


def defect(d, p):
    return d // gcd(d, pow(p, int(n_order(p, rad(d))), d) - 1)


def norm(d, coefficients):
    return abs(int(phi(d).resultant(Poly.from_list(coefficients[::-1], x))))


@cache
def actual(n, d):
    den = lcm(*range(1, n + 1))
    a = [0] * d
    a[0] = den
    for k in range(1, n + 1):
        a[k % d] += den // k
    return den, a, norm(d, a)


def first_layer(a, d, p):
    b = Poly.from_list(a[::-1], x, modulus=p)
    return b.gcd(Poly(phi(d), x, modulus=p)).degree()


@cache
def row_norm(n, d, j):
    g, m = d // j, n // j
    assert g > 1 and rad(g) == rad(d) and m % g == 0
    ds = [1 + j * i for i in range(m)]
    den = lcm(*ds)
    p0 = prod(ds)
    fac = factorial(m)
    bad = prod(p**vp(fac, p) for p in factorint(j))
    assert p0 % den == 0
    assert ((p0 // den) * lcm(*range(1, m + 1)) * bad) % fac == 0
    b = [0] * g
    for i, value in enumerate(ds):
        b[i % g] += den // value
    result = norm(g, b)
    assert 0 < result <= (m * den)**phi(g).degree()
    assert j * phi(g).degree() == phi(d).degree()
    return result


def mass_controls():
    cases = list(range(3, 72, 2)) + [81, 99, 121, 169, 225, 529, 625, 841, 1089]
    norm_rows = prime_rows = above = nonempty_ordinary = nonempty_defect = 0
    for n in cases:
        for d0 in divisors(n):
            d = int(d0)
            if d == 1 or d > 55:
                continue
            den, a, r = actual(n, d)
            assert r > 0
            for j0 in divisors(d):
                j = int(j0)
                if j > 1 and rad(d // j) == rad(d):
                    row_norm(n, d, j)
                    norm_rows += 1
            for p in primerange(2, min(1050, 3 * n + 29)):
                if n % p == 0:
                    continue
                j = defect(d, p)
                if j == 1:
                    nonempty_ordinary += r % p == 0
                    continue
                prime_rows += 1
                above += p > n
                row = row_norm(n, d, j)
                # Formula (1) would bound each clipped exponent. This
                # integer-only relaxation follows by removing e_p times
                # the raw first-layer degree from the full norm valuation.
                k = first_layer(a, d, p) if r % p == 0 else 0
                if k:
                    assert k % j == 0
                    nonempty_defect += 1
                assert max(0, vp(r, p) - vp(den, p) * k) <= j * vp(row, p)
    return norm_rows, prime_rows, above, nonempty_ordinary, nonempty_defect


def exact_depth_controls():
    # Synthetic positive fibres: p^b generates the full lift subgroup.
    # The first row equals X^J-t in relative coordinates; multiplication
    # by 1+X introduces a nonconstant row without altering p-depth.
    controls = 0
    for d, p in [(9, 7), (27, 19), (25, 11), (45, 31), (49, 29)]:
        j = defect(d, p)
        g = d // j
        assert j > 1 and (p - 1) % g == 0
        u = next(u for u in range(2, p) if pow(u, g, p) == 1 and n_order(u, p) == g)
        for a in range(1, 7):
            mod = p**(a + 1)
            t = pow(u, p**a, mod) + p**a
            row = norm(g, [-t, 1])
            assert vp(row, p) == a
            poly = [-t, -t] + [0] * (j - 2) + [1, 1]
            assert vp(norm(d, poly), p) == j * a
            for e in range(4):
                raw = norm(d, [p**e * v for v in poly])
                k = first_layer([p**e * v for v in poly], d, p)
                # For e>0 every local coordinate has acquired depth e,
                # not just those in the normalized polynomial's support.
                if e:
                    assert k == phi(d).degree()
                assert vp(raw, p) == j * a + e * phi(d).degree()
                assert vp(raw, p) - e * k == j * vp(row, p)
                controls += 1

    # Actual hard third-quarter odd square, split defect J=1: the
    # relative-descent bound deliberately does not dispose of depth 2.
    n, d, p = 13225, 5, 11
    assert isqrt(n)**2 == n and isqrt(n) % 2
    t = 1 << (n.bit_length() - 1)
    assert 6*t <= 4*n < 7*t and defect(d, p) == 1
    mod = p**3
    e = 0
    while p**(e + 1) <= n:
        e += 1

    def harmonic_value(z):
        y, val = 1, p**e
        for k in range(1, n + 1):
            y = y * z % mod
            b = vp(k, p)
            val = (val + y * p**(e - b) * pow(k // p**b, -1, mod)) % mod
        return val

    z = pow(9, p**2, mod)
    assert pow(z, d, mod) == 1
    assert vp(harmonic_value(z), p) == 2
    assert vp(harmonic_value(pow(z, -1, mod)), p) == 0
    return controls


def modulus_controls():
    count = 0
    for n in range(3, 1080, 2):
        la = lcm(*(p - 1 for p in factorint(n)))

        def q_eff(m):
            return prod(p**max(0, a-1-vp(la, p)) for p,a in factorint(m).items())

        q = q_eff(n)
        assert q * rad(n)**2 >= n
        for m0 in divisors(n):
            m = int(m0)
            r = sum(pow(k, la, m) == 1 % m for k in range(m))
            assert r * q_eff(m) <= m
            assert q_eff(m)*n >= q*m
            for p in primerange(2, 26):
                if m > 1 and n % p:
                    j = defect(m, p)
                    assert pow(p, la, m//j) == 1 % (m//j)
            count += 1
    return count


if __name__ == "__main__":
    print("row norms, p-defect rows, above-degree rows, actual split/no-lift positives,"
          " actual nontrivial-defect positives:", mass_controls())
    print("synthetic deep inert-fibre checks:", exact_depth_controls())
    print("effective CRT modulus checks:", modulus_controls())
