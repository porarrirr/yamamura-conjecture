#!/usr/bin/env python3
"""Exact modular tests for root-of-unity unit signs at p=19 (SymPy)."""

from functools import lru_cache
from math import gcd, prod

from sympy import cyclotomic_poly, divisors, factorint, isprime, symbols

P = 19
X = symbols("x")


def bit(u):
    a = pow(u % P, (P - 1) // 2, P)
    assert a in (1, P - 1), u
    return int(a == P - 1)


@lru_cache(maxsize=None)
def phi_bit(d, alpha):
    delta = 0
    ones = 0
    terms = [(d, 1)]
    for q in factorint(d):
        terms += [(t // q, -mu) for t, mu in terms]
    for t, mu in terms:
        value = (pow(alpha, t, P) - 1) % P
        if value == 0:
            ones += mu
            value = t * pow(alpha, -1, P)
        delta ^= bit(value)
    assert ones in (0, 1)
    return None if ones else delta


def actual_factor(d):
    u, v = phi_bit(d, 7), phi_bit(d, 14)
    assert u is not None and v is not None
    return u ^ v


def odd_four_digits(n):
    q = 1 << (n.bit_length() - 1)
    assert 6 * q <= 4 * n < 7 * q
    a = 1
    while a * P <= n:
        a *= P
    assert a > 1 and 3 * a <= n < 4 * a
    assert gcd(n, 2 * 3 * P) == 1


def whole_bit(n):
    return bit((pow(7, n, P) - 1) * pow(6, -1, P)) ^ bit(
        (pow(14, n, P) - 1) * pow(13, -1, P)
    )


def main():
    assert (7 + 14) % 19 == 2 and (7 * 14) % 19 == 3
    assert [pow(7, j, 19) for j in range(1, 4)] == [7, 11, 1]
    assert [j for j in range(1, 19) if pow(14, j, 19) == 1] == [18]
    count = 0
    for d in (*range(1, 602, 2), 4715):
        if d % P == 0:
            continue
        phi = cyclotomic_poly(d, X, polys=True)
        for root in (7, 14):
            v = 0
            for c in phi.all_coeffs():
                v = (v * root + int(c)) % P
            assert phi_bit(d, root) == (bit(v) if v else None), (d, root)
            count += 1

    all_q = [5, 23, 41, 59, 113, 131, 149]
    multipliers = [1981, 4429, 26821, 973, 2629, 1621]
    assert all(q % 18 == 5 and isprime(q) for q in all_q)
    checks = 0
    for j, t in enumerate(multipliers, 2):
        qs = all_q[:j]
        d = prod(qs)
        n = (d * t) ** 2
        assert t % 18 == 1 and gcd(t, d) == 1
        odd_four_digits(n)
        assert actual_factor(d) == (j % 3 != 2)
        direct_n = 0
        for dd in divisors(n):
            if dd > 1:
                direct_n ^= actual_factor(dd)
        assert direct_n == whole_bit(n) == (j % 3 == 2)
        nnegative = 0
        for z in divisors(d):
            if z == 1:
                continue
            fs = list(factorint(z))
            block = 0
            for zz in divisors(z * z):
                if all(zz % q == 0 for q in fs):
                    block ^= actual_factor(zz)
            assert block == (len(fs) % 3 != 1)
            nnegative += block
            checks += 1
        assert nnegative >= 2 ** (j - 2)
    print(f"PASS: {count} direct finite-field cyclotomic evaluations; "
          f"{checks} exact support-block checks across six strict Q3 controls")


if __name__ == "__main__":
    main()
