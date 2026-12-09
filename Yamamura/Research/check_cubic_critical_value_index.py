"""Exact arithmetic controls for the cubic critical-value cross index."""
import math
from fractions import Fraction

import sympy as S

x, t = S.symbols("x t")


def vp(a, p):
    assert a != 0
    a = abs(a)
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k


def val(n, d):
    L = math.lcm(*range(1, n + 1))
    f = S.Poly(S.cyclotomic_poly(d, x), x, domain=S.ZZ)
    a = S.Poly(sum((L // k) * x**(k % d) for k in range(1, n + 1)),
               x, domain=S.ZZ).rem(f)
    return L, f, S.Poly(S.resultant(f.as_expr(), t - a.as_expr(), x),
                        t, domain=S.ZZ)


def baseline(n, d, b, p):
    i, j = vp(d, p), vp(b, p)
    a, c = d // p**i, b // p**j
    if a != c:
        return 0
    assert i != j
    r = max(i, j)
    E = vp(math.lcm(*range(1, n + 1)), p)
    h = int(S.totient(p**r))
    count = int(S.totient(a) * S.totient(p**i) * S.totient(p**j))
    z = count * (E - r + 1 + Fraction(1, p - 1) - Fraction(3, h))
    assert z.denominator == 1
    return int(z)


def check(n, d, b):
    L, f, v = val(n, d)
    _, g, w = val(n, b)
    cross = abs(int(v.resultant(w)))
    D = abs(int(f.resultant(g)))
    J, rem = divmod(cross, D**3)
    assert rem == 0 and J % 2 == 1 and J > 0
    r, s = abs(int(v.eval(-L))), abs(int(w.eval(-L)))
    B = 1
    for p in S.factorint(n):
        k = baseline(n, d, b, p)
        assert vp(J, p) >= k
        B *= p**k
        print(n, d, b, p, "baseline", k, "actual", vp(J, p))
    assert J % B == 0
    assert cross % math.gcd(r, s) == 0
    if n == 49:
        assert math.isqrt(r)**2 != r and math.gcd(r, n * J) == 1
    if (n, d, b) == (225, 3, 9):
        assert (vp(r, 3), vp(s, 3), vp(J // B, 3)) == (2, 6, 0)
    print("bits", J.bit_length(), "gcd actual", math.gcd(r, s))


def main():
    for n, d, b in [(9, 3, 9), (25, 5, 25), (49, 7, 49),
                    (441, 3, 9), (441, 3, 7), (441, 3, 21),
                    (225, 5, 15), (225, 3, 75), (225, 3, 9)]:
        check(n, d, b)
    count = 0
    for p in [3, 5, 7, 11]:
        for E in range(1, 5):
            for r in range(1, E + 1):
                h = p**(r - 1) * (p - 1)
                for j in range(1, p**E + 1):
                    assert E - vp(j, p) + Fraction(j, h) >= (
                        E - r + 1 + Fraction(1, p - 1))
                    count += 1
    assert count == 76904
    print("Taylor bound controls", count)


if __name__ == "__main__":
    main()
