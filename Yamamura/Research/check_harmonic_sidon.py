"""Exact, finite controls for harmonic-sidon.md. Python standard library."""

from functools import cache
from math import gcd, isqrt, lcm


def remainder(a, b):
    """Polynomial reduction over Z against a monic divisor."""
    a = list(a)
    assert b[-1] == 1
    for i in range(len(a) - len(b), -1, -1):
        m = a[i + len(b) - 1]
        for j, c in enumerate(b):
            a[i + j] -= m * c
    return tuple(a[:len(b) - 1])


@cache
def phi(n):
    """Coefficients of the cyclotomic polynomial, lowest first."""
    a = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        b = phi(d)
        out = [0] * (len(a) - len(b) + 1)
        for i in range(len(out) - 1, -1, -1):
            out[i] = m = a[i + len(b) - 1]
            for j, c in enumerate(b):
                a[i + j] -= m * c
        assert not any(a)
        a = out
    return tuple(a)


def coefficients(n):
    L = lcm(*range(1, n + 1))
    return [L] + [L // k for k in range(1, n + 1)]


def products(n):
    a = coefficients(n)
    values = []
    for j in range(n):
        v = [0] * n
        for k, c in enumerate(a):
            v[(j * k) % n] += c
        values.append(v)

    seen = set()
    for j, u in enumerate(values):
        for v in values[j:]:
            w = [0] * n
            for r, cr in enumerate(u):
                if cr:
                    for s, cs in enumerate(v):
                        w[(r + s) % n] += cr * cs
            key = remainder(w, phi(n))
            assert any(key) and key not in seen
            seen.add(key)
    return len(seen)


def dyadic(n):
    """All ordered midpoint, midpoint, nonzero half-gap triples."""
    depth = (n - 1).bit_length()
    def fold(i):
        return min(i % n, -i % n)
    total = 0
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            r = 1
            if u and v:
                while (2 * (r * u % n) < n) == (2 * (r * v % n) < n):
                    r *= 2
                    assert r < 2**depth
            assert gcd(r, n) == 1
            for h in range(1, n):
                a = fold(r * (u + h)) - fold(r * (u - h))
                b = fold(r * (v - h)) - fold(r * (v + h))
                assert a * b >= 0 and (a or b)
                total += 1
    return total


def first_split(n):
    p = 2 * n + 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 2 * n
    z = next(x for x in range(2, p)
             if pow(x, n, p) == 1 and all(pow(x, d, p) != 1 for d in range(1, n)))
    return p, z


def derivative(n):
    p, z = first_split(n)
    a = coefficients(n)
    count = 0
    for i in range(1, n):
        s = pow(z, i, p)
        # The kth coefficient of the difference with c = 1.
        d = [0] + [((1 - pow(s, -k, p)) * pow(k * (1 - s), -1, p)) % p
                   for k in range(1, n + 1)]
        assert d[0] == d[n] == 0
        for j in range(1, n):
            t = pow(z, j, p)
            db = sum(k * (a[k] + d[k]) * pow(t, k - 1, p)
                     for k in range(1, n + 1)) % p
            assert (db != 0) == (i == j)
            count += 1
    return count


if __name__ == "__main__":
    degrees = range(3, 50, 2)
    print("distinct unordered products, summed by degree:", sum(map(products, degrees)))
    print("dyadic triples:", sum(map(dyadic, degrees)))
    print("derivative tests:", sum(map(derivative, degrees)))
