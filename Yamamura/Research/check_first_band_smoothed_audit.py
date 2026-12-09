"""Exact arithmetic controls for the smoothed first-band audit (not a proof of the analytic input)."""
from fractions import Fraction
from math import lcm
import sympy as s


def powmod(a, e, f):
    z = s.Poly(1, a.gens[0], modulus=a.get_modulus())
    while e:
        if e & 1:
            z = (z * a).rem(f)
        a = (a * a).rem(f)
        e //= 2
    return z


def main():
    B = 2**17
    assert 360**2 < B
    assert 17 * Fraction(7, 10) < 12
    c = Fraction(6, 7)*40 + 48 + 1
    assert c == Fraction(583, 7) < 84 == Fraction(7, 30)*360
    assert Fraction(7, 10)**2 < Fraction(1, 2)
    assert Fraction(6, 7)**4 > Fraction(1, 2)
    assert Fraction(6, 5)**4 > 2
    print("Exact cutoff comparison PASS:", c, "< 84")
    x = s.symbols("x")
    profiles = {
        4: {47: (4,), 13: (1, 3), 7: (1, 1, 2)},
        5: {67: (5,), 13: (1, 4), 7: (2, 3)},
        6: {7: (6,), 17: (1, 5), 11: (1, 2, 3)},
        7: {23: (7,), 11: (1, 6), 31: (2, 5)},
    }
    count = 0
    for n, rows in profiles.items():
        D = lcm(*range(1, n+1))
        f = D + sum(D//i*x**i for i in range(1, n+1))
        for p, ds in rows.items():
            assert p > n and s.isprime(p)
            F = s.Poly(f, x, modulus=p).monic()
            assert F.degree() == n and s.gcd(F, F.diff()).degree() == 0
            X = s.Poly(x, x, modulus=p)
            r = X
            for k in range(1, n+1):
                r = powmod(r, p, F)
                assert s.gcd(F, r-X).degree() == sum(j for j in ds if k % j == 0)
                count += 1
        print(n, "three squarefree Frobenius profiles PASS")
    assert count == 66
    print("66 Frobenius gcd-degree tests PASS; SymPy", s.__version__)


if __name__ == "__main__":
    main()
