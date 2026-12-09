"""Exact modular certificates for local-inertia-cluster-sign.md."""
from math import isqrt

from sympy import Poly, Symbol

X = Symbol("X")
ROWS = [
    (49, 88725463, 63470053, 1798625791568083, 440520415462129),
    (441, 43, 13, 1561, 1462),
    (441, 103, 46, 3445, 4841),
    (441, 127, 17, 11447, 3175),
]


def poly(coeffs, p):
    return Poly.from_list(coeffs[::-1], X, modulus=p)


def check(n, p, a, lift, value):
    assert isqrt(n)**2 == n and n % 2 == 1
    assert 4*n // (1 << (n.bit_length()-1)) == 6
    assert p > 2 and all(p % d for d in range(2, isqrt(p)+1))
    assert n % p != 0
    d = poly([1]*n, p)
    if p > n:
        f = poly([1] + [pow(k, -1, p) for k in range(1, n+1)], p)
        u = 1
    else:
        assert p >= 5 and p*p > n
        m = n // p
        f = poly([0] + [pow(k, -1, p) for k in range(1, m+1)], p)
        assert f.gcd(f.diff()).degree() == 0
        u = p
    assert f.gcd(d).monic() == poly([-a, 1], p)
    assert a != 1 and pow(a, n, p) == 1
    mod = p*p
    zeta = (a - p*((pow(a,n,mod)-1)//p)*pow(n*pow(a,n-1,p),-1,p)) % mod
    assert zeta == lift and pow(zeta,n,mod) == 1
    result, power = u, 1
    for k in range(1, n+1):
        power = power*zeta % mod
        c = pow(k//p,-1,mod) if u == p and k % p == 0 else u*pow(k,-1,mod)
        result = (result + c*power) % mod
    assert result == value and result % p == 0 and result != 0
    print(n, p, a, zeta, result, "PASS")


if __name__ == "__main__":
    for row in ROWS:
        check(*row)
