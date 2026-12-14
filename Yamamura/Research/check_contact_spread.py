"""Exact ramified distances and a finite-place test of the unmarked tensor."""
from fractions import Fraction
from functools import cache
from math import comb, gcd, isqrt, lcm


def order_exponent(d, q):
    e = 0
    while d > 1:
        d, r = divmod(d, q)
        assert not r
        e += 1
    return e


def distance(q, b, r, s):
    base = 2*(b-r) + 1 + Fraction(1, q-1)
    return base if s == r else base + 1 - Fraction(1, q**(s-r))


@cache
def binomial_row(q, e, i):
    return [(j, comb(j, i) % q) for j in range(i, e) if comb(j, i) % q]


def ramified(q, b):
    """Reduce A(z)-A(z^h) modulo Phi_(q^s), then expand at 1."""
    n = q**b
    L = lcm(*range(1, n+1))
    count = 0
    for s in range(1, b+1):
        d = q**s
        step = d//q
        e = d-step
        c = [0]*d
        for j in range(1, n+1):
            c[j % d] += L//j
        for h in range(d):
            if h == 1:
                continue
            v = c.copy()
            for j, a in enumerate(c):
                v[h*j % d] -= a
            # z^(e+i) = -sum_{k=0}^{q-2} z^(i+k*step).
            row = [v[j] - v[e+j % step] for j in range(e)]
            assert any(row)
            k = 0
            while all(x % q == 0 for x in row):
                row = [x//q for x in row]
                k += 1
            # The binomial change of basis is unimodular. The first
            # nonzero coefficient mod q gives the fractional valuation.
            i = next(i for i in range(e)
                     if sum(row[j]*a for j, a in binomial_row(q, e, i)) % q)
            r = order_exponent(d//gcd(h-1, d), q)
            val = k + Fraction(i, e)
            assert val == distance(q, b, r, s), (q, b, r, s, h, val)
            count += 1
    print(f"q={q}, b={b}, n={n}: {count} representatives")


def split():
    """Use genuine roots mod p^3. Constants here are absolute, not shifts."""
    p = 601
    assert all(p % i for i in range(2, isqrt(p)+1))
    m = p**3
    z = pow(301, p**2, m)
    assert pow(z, 25, m) == 1 and pow(z, 5, p) != 1
    L = lcm(*range(1, 26))
    values = [sum((L//j)*pow(z, i*j, m) for j in range(1, 26)) % m
              for i in range(1, 25)]
    for t in (1, 334, 1536, 334+53*p):
        low = high = 1
        for i, a in enumerate(values, 1):
            if i % 5:
                high = high*(a+t*L) % m
            else:
                low = low*(a+t*L) % m

        def leading(x):
            assert x
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            return k, x % p

        i, u = leading(low)
        j, v = leading(high)
        sign = 1 if pow(u*v, (p-1)//2, p) == 1 else -1
        print(f"constant={t}: ({i},{u}) ({j},{v}), unit sign={sign:+}")
        expected = {1: (0, 0, 1), 334: (1, 1, 1), 1536: (1, 1, -1)}
        if t in expected:
            assert (i, j, sign) == expected[t]
        else:
            assert sorted((i, j)) == [1, 2]


if __name__ == '__main__':
    split()
    for prime, top in [(3, 6), (5, 4), (7, 3), (11, 2), (13, 2)]:
        for power in range(1, top+1):
            ramified(prime, power)
