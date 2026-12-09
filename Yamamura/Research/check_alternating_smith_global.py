"""Exact arithmetic controls; requires SymPy. No prime factorization of actual norms."""
from itertools import product
from math import gcd, lcm, prod, isqrt
from random import Random
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


def chain(values):
    a = list(values)
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            a[i], a[j] = gcd(a[i], a[j]), lcm(a[i], a[j])
    assert all(y % x == 0 for x, y in zip(a, a[1:]))
    return a


def intervals(values):
    a = chain(values)
    if len(a) % 2:
        a.insert(0, 1)
    return list(zip(a[::2], a[1::2]))


def odd_layer(values):
    return prod(hi // lo for lo, hi in intervals(values))


def overlap(a, b):
    return prod(gcd(u, v) // gcd(gcd(u, v), lcm(l, k))
                for l, u in intervals(a) for k, v in intervals(b))


def square(x):
    return isqrt(x)**2 == x


def verify_blocks(blocks):
    values = sum(blocks, [])
    o = odd_layer(values)
    h = prod(gcd(a, b) for a in values for b in values)
    cuts = 1
    for mask in range(1 << len(blocks)):
        cuts = lcm(cuts, prod(gcd(a, b)
            for i, block in enumerate(blocks) if (mask >> i) & 1
            for j, other in enumerate(blocks) if not ((mask >> j) & 1)
            for a in block for b in other))
    e, rem = divmod(h, cuts**4)
    assert rem == 0 and e % o == 0 and isqrt(isqrt(e // o))**4 == e // o
    assert lcm(*values) % o == 0 and prod(values) % o == 0 and square(prod(values) // o)
    a, b = blocks[0], sum(blocks[1:], [])
    assert odd_layer(a) * odd_layer(b) == o * overlap(a, b)**2
    return e, o


def actual(n):
    x = sp.symbols('x')
    L = lcm(*range(1, n + 1))
    A = sp.Poly(L + sum((L // i) * x**i for i in range(1, n+1)), x, domain=sp.ZZ)
    blocks = []
    for d in sp.divisors(n)[1:]:
        phi = sp.Poly(sp.cyclotomic_poly(d, x), x, domain=sp.ZZ)
        f, k = A.rem(phi), phi.degree()
        columns = []
        for _ in range(k):
            columns.append([int(f.nth(j)) for j in range(k)])
            f = (f * sp.Poly(x, x)).rem(phi)
        mat = sp.Matrix(columns).T
        snf = smith_normal_form(mat, domain=sp.ZZ)
        vals = [abs(int(snf[i, i])) for i in range(k)]
        assert prod(vals) == abs(int(mat.det(method='domain-ge'))) == int(phi.resultant(A))
        blocks.append(vals)
    e, o = verify_blocks(blocks)
    large = o
    while (g := gcd(large, L)) > 1:
        large //= g
    assert not square(large)
    print(n, e.bit_length(), o.bit_length(), isqrt(isqrt(e // o)), large.bit_length())
    if n == 25:
        assert e == o * 31**4
        assert o.bit_length() == 820 and e.bit_length() == 840
        assert o % 751 == 0 and o % (751**2) != 0
        # Independent mod-p^2 resultant, via the exact resultant above.
        total = prod(a for block in blocks for a in block)
        assert total % 751 == 0 and total % (751**2) != 0


if __name__ == '__main__':
    rng = Random(396397)
    for _ in range(1000):
        blocks = [[prod(p**rng.randrange(5) for p in (2,3,5,7))
                   for _ in range(rng.randrange(1, 5))]
                  for _ in range(rng.randrange(2,5))]
        verify_blocks(blocks)
    for n in (9,15,25):
        actual(n)
    print('PASS: 1000 arithmetic profiles; 3 actual degrees')
