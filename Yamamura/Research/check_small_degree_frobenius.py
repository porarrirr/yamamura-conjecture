#!/usr/bin/env python3
"""Exact, dependency-free certificates of Frobenius cycle types for n=4..11."""
from math import gcd, isqrt

# In order: n-cycle, (n-1)-cycle, one 2-cycle with all other cycles odd.
CASES = {
    4: (47, 13, 7), 5: (67, 13, 7), 6: (7, 17, 11),
    7: (23, 11, 31), 8: (17, 19, 31), 9: (11, 17, 53),
    10: (17, 23, 67), 11: (19, 17, 13),
}
EXPECTED_TWO = {4: [1, 1, 2], 5: [2, 3], 6: [1, 2, 3], 7: [2, 5],
                8: [1, 2, 5], 9: [1, 1, 2, 5], 10: [2, 3, 5], 11: [2, 9]}


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def trim(a, p):
    a = [v % p for v in a]
    while a and not a[-1]:
        a.pop()
    return a


def sub(a, b, p):
    return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))], p)


def mul(a, b, p):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] = (c[i+j] + u*v) % p
    return trim(c, p)


def rem(a, b, p):
    a, b = trim(a, p), trim(b, p)
    assert b
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        d, u = len(a) - len(b), a[-1]*inv % p
        for i, v in enumerate(b):
            a[i+d] = (a[i+d] - u*v) % p
        a = trim(a, p)
    return a


def pgcd(a, b, p):
    while b:
        a, b = b, rem(a, b, p)
    assert a
    return trim([v * pow(a[-1], -1, p) for v in a], p)


def ppow(a, exponent, f, p):
    b = [1]
    while exponent:
        if exponent & 1:
            b = rem(mul(b, a, p), f, p)
        a = rem(mul(a, a, p), f, p)
        exponent //= 2
    return b


def cycle_degrees(n, p):
    assert prime(p) and p > n
    # Reduction of the monic rational polynomial n F_n.
    f = [n % p] + [n * pow(k, -1, p) % p for k in range(1, n + 1)]
    assert len(f) == n + 1 and f[-1] == 1
    deriv = trim([k*f[k] for k in range(1, n+1)], p)
    assert pgcd(f, deriv, p) == [1], (n, p, 'not squarefree')
    h, counts, ds, profile = [0, 1], {}, [], []
    for j in range(1, n + 1):
        h = ppow(h, p, f, p)
        g = pgcd(f, sub(h, [0, 1], p), p)
        D = len(g) - 1
        profile.append(D)
        k = D - sum(d*c for d, c in counts.items() if j % d == 0)
        assert k >= 0 and k % j == 0
        counts[j] = k // j
        ds.extend([j] * counts[j])
    assert sum(ds) == n
    return ds, profile


def main():
    total = 0
    for n, (a, b, c) in CASES.items():
        for p, expected in [(a, [n]), (b, [1, n-1]), (c, EXPECTED_TWO[n])]:
            ds, profile = cycle_degrees(n, p)
            assert ds == expected, (n, p, ds, expected)
            if p == c:
                assert ds.count(2) == 1 and all(d % 2 for d in ds if d != 2)
            print(f'n={n:2} p={p:2} factors={ds} gcd-degrees={profile}')
            total += 1
    print(f'PASS: {total} squarefree Frobenius profiles; degrees 4 through 11.')


if __name__ == '__main__':
    main()
