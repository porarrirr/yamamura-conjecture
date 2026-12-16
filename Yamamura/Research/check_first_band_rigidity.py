"""Finite checks only. Python 3.12.16 and SymPy 1.14.0."""

from fractions import Fraction as F
from math import lcm

from sympy import Poly, cyclotomic_poly, primerange, symbols, totient


def margins():
    t0, t1, beta = F(4999, 10000), F(2399, 10000), F(26, 25)
    assert 2 * t0 < 1
    assert 1 - t0 - t1 > beta / 4
    assert 1 - 2 * t1 > beta / 2
    upper = 4 / t0 + 2 / t1
    # log 2 = 2 atanh(1/3). Majorize the tail by a geometric series.
    lo = 2 * sum(F(1, (2*k+1) * 3**(2*k+1)) for k in range(5))
    hi = lo + F(2, 11 * 3**11) * F(9, 8)
    assert F(6931, 10000) < lo < hi < F(694, 1000)
    # (2-4u)^2 - (2-2u/t0)^2 <= 2u(2/t0-4) * 2 on [1/4,2/5].
    assert 4 * F(2, 5) * (2 / t0 - 4) < F(2, 1000)
    lower = 16 + 4 * lo - F(12, 5) - hi / 500
    assert upper < F(1634, 100) < F(1637, 100) < lower
    print("energy upper <", F(1634, 100), "lower >", F(1637, 100))


def packets():
    x = symbols("x")
    phis = [(b, Poly(cyclotomic_poly(b, x), x), int(totient(b))) for b in range(3, 26)]
    checks = shared = higher = 0
    for n in range(2, 82):
        den = lcm(*range(1, n+1))
        poly = Poly.from_list([den//i for i in range(n, 0, -1)] + [den], x)
        rows = [(b, t, int(phi.resultant(poly))) for b, phi, t in phis]
        for p in primerange(2, n+1):
            q = p
            while q * p <= n:
                q *= p
            if n >= 2 * q:
                continue
            c = (den // q) % p
            assert c != 0
            for b, t, value in rows:
                assert value % p == pow(c, t, p)
                assert pow(value, (p-1)//2, p) == 1
                checks += 1
                shared += (b % p == 0)
                higher += (q > p)
    assert shared and higher
    print("packet tests", checks, "p divides index", shared, "higher powers", higher)


if __name__ == "__main__":
    margins()
    packets()
