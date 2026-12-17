"""Finite controls for effective-towers.md, independent of the estimates."""

from fractions import Fraction
from math import isqrt, lcm

BASE = 7
ORDERS = [(2, 5, 13, 131), (2, 13, 181, 155299), (3, 41, 73, 5987), (4, 17, 433, 14723)]
PERIOD = 1080


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def check_order(v, r, s, p):
    assert all(prime(k) for k in (r, s, p))
    assert r < s and (s - 1) % r and p % 4 == 3
    assert all((k - 1) % 2 ** (v + 1) == 2**v for k in (r, s))
    assert all(pow(BASE, (k - 1) // 2, k) == k - 1 for k in (r, s))
    assert pow(-2, r * s, p) == 1 and all(pow(-2, k, p) != 1 for k in (r, s))
    assert PERIOD % (lcm(r - 1, s - 1) // 2) == 0


def bad_digits(p):
    # Split off the two terms at multiples of p.
    m = p * p
    z = pow(-2, p, m)
    assert pow(z, p, m) == z
    u = (z + z * z * pow(2, -1, m)) % m
    for k in range(1, 2 * p):
        if k != p:
            u = (u + p * pow(z, k, p) * pow(k, -1, p)) % m
    bad = []
    for k in range(p):
        if k:
            u = (u + p * pow(z, 2 * p + k, p) * pow(k, -1, p)) % m
        assert u % p == 0
        if u == 0:
            bad.append(k)
    counts = {}
    for i, left in enumerate(bad):
        for right in bad[i + 1:]:
            gap = right - left
            counts[gap] = counts.get(gap, 0) + 1
    assert all(n <= gap - 1 for gap, n in counts.items())
    return bad


def indicator(c, t, r, s, p):
    d = r * s
    x = pow(-2, c * c * pow(BASE * BASE, t, d) % d, p)
    assert (x == 1) == (c % d == 0)
    return int(x == 1 or pow(3 * (1 - x), (p - 1) // 2, p) == p - 1)


def check_weights(c):
    weight = [Fraction(1)] * PERIOD
    odd = 1
    for v in (2, 3, 4):
        level = [row[1:] for row in ORDERS if row[0] == v]
        mass = sum(Fraction(1, r * s) for r, s, _ in level)
        for r, s, _ in level:
            odd = lcm(odd, (r - 1) // 2**v, (s - 1) // 2**v)
        shift = odd * 2 ** (v - 2)
        old = sum(weight)
        for t in range(PERIOD):
            assert weight[t] == weight[(t + shift) % PERIOD]
        for t in range(PERIOD):
            a = Fraction(0)
            for r, s, p in level:
                value = indicator(c, t, r, s, p)
                other = indicator(c, t + shift, r, s, p)
                assert value + other == 1 + int(c % (r * s) == 0)
                a += Fraction(value, r * s)
            a /= mass
            weight[t] *= 1 - 3 * a**2 + 2 * a**3
        assert 2 * sum(weight) <= old
    return sum(weight) / PERIOD


def main():
    for v, r, s, p in ORDERS:
        check_order(v, r, s, p)
        print(f"p={p}, bad digits={bad_digits(p)}")
    for c in (1, 5, 65, 131**2 * 65, 41 * 73):
        print(f"c={c}, average final weight={check_weights(c)}")


if __name__ == "__main__":
    main()
