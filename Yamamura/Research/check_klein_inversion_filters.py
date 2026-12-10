"""Exact residue and cyclotomic controls for the mixed 3,7 filters.

Requires Python 3 and SymPy for five small cyclotomic polynomial controls.
The F_64 and binary group algebra calculations themselves use only stdlib.
"""
from functools import reduce
from itertools import product
from operator import xor
from sympy import Poly, cyclotomic_poly, symbols

H = (1, 4, 16)
P = (1, 8, 55, 62)
J = tuple(h*t % 63 for h in H for t in P)
LABELS = (1, 5, 25)


def mul_f64(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67  # X^6+X+1
    return z


def powers_f64():
    w = [1]
    for _ in range(63):
        w.append(mul_f64(w[-1], 2))
    assert len(set(w[:-1])) == 63 and w[-1] == 1 and 0 not in w
    return w[:-1]


def short_log_coefficients(n):
    M = 1 << (n.bit_length()-1)
    assert 6*M <= 4*n < 7*M
    j0 = M//4
    def scaled(j):
        q = j & -j
        return (M//q)*pow(j//q, -1, 8) % 8
    assert [scaled(j0*k) for k in range(1, 7)] == [4, 2, 4, 1, 4, 6]
    # Any smaller 2-power in a denominator contributes zero mod 8.
    assert (M//(j0//2)) % 8 == 0


def top_layers():
    """Compare actual product in Z[X]/(8,Phi_d) with its claimed layer."""
    x = symbols("X")
    for d, r in ((189, 3), (567, 3), (147, 7), (441, 7), (1323, 7)):
        # a dictionary product is cheap when reducing at each multiplication
        mod = Poly(cyclotomic_poly(d, x), x)
        xx = Poly(x, x)

        def xp(j):
            # Python three-argument pow is not supplied for Poly.
            return Poly(x**(j % d), x).rem(mod).trunc(8)

        def u(k):
            return (Poly(1, x) + 2*(xp(-2*k)-xp(2*k)) +
                    4*(xp(-3*k)+xp(-k)+xp(k)))

        z = xx**0
        for k in range(r):
            z = (z*u(1+k*d//r)).rem(mod).trunc(8)
        expected = (Poly(5, x) + (4*xp(-3) if r == 3 else 0)).rem(mod).trunc(8)
        assert z == expected, (d, r, z, expected)


def dyadic_tables():
    w = powers_f64()
    def total(seq):
        return reduce(xor, (w[i % 63] for i in seq), 0)
    def u(g):
        return total((2*g, -2*g, 6*g, -6*g))
    def bit(g, tau):
        ans = reduce(xor, (u(g*h) ^ u(g*tau*h) for h in H), 0)
        assert ans in (0, 1)
        return ans
    for tau in (8, 55):
        assert tuple(bit(g, tau) for g in LABELS) == (0, 1, 0)
        assert tuple(bit(g, tau)^bit(-5*g, tau) for g in LABELS) == (1, 1, 0)
    assert tuple(total(g*j for j in J) for g in LABELS) == (1, 0, 1)
    for g in range(1, 63):
        from math import gcd
        if gcd(g, 63) != 1:
            continue
        # Full-inversion squareclass for a>=2: w^(9g)+w^(-9g)
        # lies in F_8; its relative trace from the F_64 place vanishes.
        assert total((9*g,-9*g)) == total((9*g*8,-9*g*8))


def klein_algebra():
    # group index is the pair of binary tau3,tau7 powers
    def mul_by_rotation(mask, j):
        return sum(((mask >> i) & 1) << (i^j) for i in range(4))
    for directions in ((1,2),(1,3),(2,3)):
        annihilators = []
        for mask in range(16):
            if all(mask == mul_by_rotation(mask,j) for j in directions):
                annihilators.append(mask)
        assert annihilators == [0,15]
    for p, expected in ((883, 1), (36847, 55), (503, 62)):
        assert p % 63 == expected
        assert [t for t in P if p % 63 in {h*t % 63 for h in H}] == [expected]

if __name__ == "__main__":
    for n in (441,1750329,466948881):
        short_log_coefficients(n)
    top_layers()
    dyadic_tables()
    klein_algebra()
    print("Klein filter replay passed: exact mod-8 cyclotomic layers, dyadic words, sectors")
