"""Exact rational cyclotomic norm controls (not a local splitting-field test)."""
from fractions import Fraction
from math import comb, lcm
import sympy as sp


def vp(k, p):
    k = abs(int(k))
    assert k
    a = 0
    while k % p == 0:
        k //= p
        a += 1
    return a


def check(n, p):
    x = sp.Symbol('x')
    a = vp(n, p)
    L = lcm(*range(1, n + 1))
    P = sp.Poly(L + sum((L // k) * x**k for k in range(1, n + 1)), x)
    h = vp(P.eval(1), p) - vp(L, p)
    for j in range(1, a + 1):
        f = (p - 1) * p**(j - 1)
        target = a - 2*j + Fraction(p, p-1)
        assert vp(comb(n, p**j), p) == a-j
        for k in range(1, n + 1):
            actual = vp(comb(n, k), p) - vp(k, p) + Fraction(k, f)
            assert actual == target if k == p**j else actual > target
        phi = sp.Poly(sp.cyclotomic_poly(p**j, x), x)
        diff = P - sp.Poly(P.eval(1), x)
        norm_diff = phi.resultant(diff.rem(phi))
        norm_val = phi.resultant(P.rem(phi))
        assert vp(norm_diff, p) - f*vp(L, p) == f*target
        observed = vp(norm_val, p) - f*vp(L, p)
        assert observed == min(f*h, f*target)
        assert observed % 2 == int(h > target)
        b = a - Fraction(1, f)
        assert target < 3*b + Fraction(2, p-2)
        print(n, p, j, h, str(target), observed)
    return a


if __name__ == '__main__':
    print('n p j v(F(1)) v(F(z)-F(1)) v(Norm F(z))')
    count = sum(check(n, p) for n, p in [(3,3),(9,3),(21,3),(25,5),(27,3),(45,3),(45,5),(49,7),(81,3),(225,3),(225,5),(441,7)])
    print(f'PASS: {count} exact cyclotomic norm layers; SymPy {sp.__version__}')
