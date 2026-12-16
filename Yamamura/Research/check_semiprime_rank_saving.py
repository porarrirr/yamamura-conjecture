"""Finite controls for two-variable signs with frozen complementary residues.

Python 3.12 standard library. The tests enumerate whole finite grids of
residues, without checking any asymptotic estimates on their averages.
"""

from math import isqrt

INDICES = [(i, j) for j in range(3) for i in range(3) if i + j]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def walsh(histogram):
    out = histogram[:]
    d = 1
    while d < len(out):
        for k in range(0, len(out), 2*d):
            for i in range(k, k+d):
                a, b = out[i], out[i+d]
                out[i], out[i+d] = a+b, a-b
        d *= 2
    return out


def test_grid(s, u, b0, r0):
    h = (s-1)//u
    assert is_prime(s) and is_prime(u) and h*u == s-1 and s % 8 == 5
    assert u**50 > s**27 and pow(-2, h, s) != 1
    assert b0 % 2 and r0 % 2
    theta = pow(-2, u*pow(u, -1, h), s)
    g = -2 * pow(theta, -1, s) % s
    assert pow(theta, h//2, s) == s-1 and g != 1 and pow(g, u, s) == 1
    table = []
    for k, (i, j) in enumerate(INDICES):
        t = pow(theta, b0**i * r0**j, s)
        entries = []
        for v in range(u):
            c = pow(3*(1-t*pow(g, v, s)), (s-1)//2, s)
            assert c in (1, s-1)
            entries.append((c == s-1) << k)
        table.append(entries)
    histogram = [0]*256
    checks = 0
    for x in range(1, u):
        powers = (1, x, x*x % u)
        for y in range(1, u):
            q = (1, y, y*y % u)
            row = sum(t[powers[i]*q[j] % u] for t, (i, j) in zip(table, INDICES))
            histogram[row] += 1
            if x <= 8 and y <= 8:
                b = b0 + h*((x-b0) * pow(h, -1, u) % u)
                r = r0 + h*((y-r0) * pow(h, -1, u) % u)
                direct = [pow(3*(1-pow(-2, b**i*r**j, s)), (s-1)//2, s)
                          for i, j in INDICES]
                assert all(c in (1, s-1) for c in direct)
                assert row == sum((c == s-1) << k for k, c in enumerate(direct))
                checks += 1
    n = (u-1)**2
    spectrum = walsh(histogram)
    assert spectrum[0] == n
    minimum = (n-max(abs(v) for v in spectrum[1:]))//2
    assert 5*minimum >= u*u
    print("s", s, "h", h, "u", u, "grid", n, "minimum both signs",
          minimum, "direct checks", checks)


if __name__ == "__main__":
    test_grid(19709, 379, 13, 27)
    test_grid(19861, 331, 15, 43)
    test_grid(19853, 709, 3, 17)
