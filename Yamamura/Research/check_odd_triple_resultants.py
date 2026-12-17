"""Direct checks independent of the next-digit formula. Requires SymPy."""
from math import lcm

from sympy import Poly, Symbol, cyclotomic_poly

from check_odd_triple_digits import xpow_mod

X = Symbol("X")


def check_unramified(p, m, ds, expected):
    n = m*m
    a = 1
    while a*p <= n:
        a *= p
    assert n % p and a >= p*p
    j = n//a
    f = [j*pow(k, -1, p) % p for k in range(1, j+1)]
    r = xpow_mod(n, f, p)
    r[0] -= 1
    F = Poly.from_list(f[::-1], X, modulus=p)
    G = Poly.from_list(r[::-1], X, modulus=p)
    # Count all common roots, without using the list of their residues.
    assert F.eval(1) % p and F.gcd(G).degree() == len(ds)
    residues = []
    for d in ds:
        assert n % d == 0 and (p-1) % d == 0
        # Compute a*F_n modulo (p^2, X^d-1) directly by index.
        # The constant and indices not divisible by a/p give zero.
        c = [0]*d
        for k in range(1, n//(a//p)+1):
            numerator, unit = (p, k) if k % p else (1, k//p)
            c[(a//p*k) % d] += numerator*pow(unit, -1, p*p)
        P = Poly.from_list([v % (p*p) for v in c[::-1]], X, domain="ZZ")
        v = int(Poly(cyclotomic_poly(d, X), X, domain="ZZ").resultant(P)) % (p*p)
        assert v % p == 0 and v
        residues.append(v)
    assert residues == expected
    print(p, m, ds, residues)


def check_ramified():
    n = 55**2
    L = lcm(*range(1, n+1))
    c = [L]+[L//k for k in range(1, n+1)]
    assert all(v % 121 == 0 for i, v in enumerate(c) if i % 121)
    P = Poly.from_list([v % 121 for v in c[::121]][::-1], X, domain="ZZ")
    D = int(Poly.from_list([1]*25, X, domain="ZZ").resultant(P)) % 121
    assert D == 22 and P.eval(1) % 11 == 3
    print(11, 55, D, P.eval(1) % 11)


if __name__ == "__main__":
    check_unramified(331, 21945, (15, 55, 165), [93011, 85398, 58918])
    check_unramified(439, 110595, (3, 73, 219), [17121, 25462, 104482])
    check_unramified(13, 93, (3,), [156])
    check_ramified()
