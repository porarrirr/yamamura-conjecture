"""Exact controls for harmonic-repeated-depth.md. Python 3, no dependencies."""

from math import gcd, isqrt, lcm, prod
import platform


def value(f, x, mod):
    s = 0
    for c in reversed(f):
        s = (s * x + c) % mod
    return s


def plus(f, g, j):
    out = f + [0] * max(0, len(g) - len(f))
    for i, c in enumerate(g):
        out[i] += j * c
    while out and not out[-1]:
        out.pop()
    return out


def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, c in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += c*b
    return out


def resultant(f, g):
    """Absolute Sylvester determinant by fraction-free elimination."""
    if not f or not g:
        return 0
    if f[-1] == 1 and len(f) > 1:
        while len(g) >= len(f):
            g = plus(g, [0]*(len(g)-len(f)) + f, -g[-1])
        if not g:
            return 0
    n, m = len(f) - 1, len(g) - 1
    a = [[0]*i + h + [0]*(k-1-i) for h, k in [(f, m), (g, n)] for i in range(k)]
    last = 1
    for i in range(n+m-1):
        t = next((u for u in range(i, n+m) if a[u][i]), None)
        if t is None:
            return 0
        a[i], a[t] = a[t], a[i]
        row = a[i]
        for k in range(i+1, n+m):
            r = a[k]
            for j in range(i+1, n+m):
                r[j] = (r[j]*row[i] - r[i]*row[j]) // last
        last = row[i]
    return abs(a[-1][-1])


def valuation(x, p, cap):
    for e in range(cap):
        if x % p:
            return e
        x //= p
    return cap


def data(q):
    n = q*q
    L = lcm(*range(1, n+1))
    return [L] + [L//j for j in range(1, n+1)], [
        int(i % q == 0) for i in range(n-q+1)]


def primitive_lift(q, p, prec):
    n = q*q
    z = next(r for i in range(2, p) if (r := pow(i, (p-1)//n, p)) and pow(r, q, p) != 1)
    z = pow(z, p**(prec-1), p**prec)
    assert pow(z, n, p**prec) == 1 and pow(z, q, p) != 1
    return z


def test_pencil(q, p, depth, b):
    n = q*q
    A, phi = data(q)
    prec = 10
    mod = p**prec
    z = primitive_lift(q, p, prec)
    roots = [pow(z, i, mod) for i in range(1, n) if i % q]
    if depth:
        shift = ((p**depth - value(A, z, mod)) * pow(A[0], -1, mod)) % mod
        A[0] *= 1+(shift % p**(depth+1))
    else:
        z = next(y for y in roots if value(A, y, p) == 0)
    W = [p**b-(z % p**(b+1)), 1]
    if depth in (3, 5):
        W = mul(W, W)
    ds = [valuation(value(A, y, mod), p, prec) for y in roots]
    bs = [valuation(value(W, y, mod), p, prec) for y in roots]
    assert max(ds+bs) < prec
    assert ds[roots.index(z)] == (depth or 1)
    clipped = sum(min(d, 2*c) for d, c in zip(ds, bs))
    first = sum(min(d, c) for d, c in zip(ds, bs))
    left = gcd(*(resultant(A, plus(W, phi, j)) for j in range(n+1)))
    right = gcd(*(resultant(phi, plus(A, mul(W, W), j)) for j in range(n+1)))
    assert left and right
    assert valuation(left, p, prec) == valuation(right, p, prec) == clipped
    for l in range(2, n+1):
        while left % l == 0:
            left //= l
        while right % l == 0:
            right //= l
    assert left == right
    single = gcd(*(resultant(phi, plus(A, W, j)) for j in range(n+1)))
    assert valuation(single, p, prec) == first
    assert resultant(A, W) % left == 0
    return clipped, clipped-first


def certify_prime(p, factors):
    # Lucas criterion. The factor list is complete and checked by trial division.
    assert p-1 == prod(l**e for l, e in factors.items())
    for l in factors:
        assert l >= 2 and all(l % d for d in range(2, isqrt(l)+1))
    assert any(pow(g, p-1, p) == 1 and
               all(gcd(pow(g, (p-1)//l, p)-1, p) == 1 for l in factors)
               for g in range(2, 500))


def test_signed():
    p, mod = 130594231, 130594231**6
    certify_prime(p, {2: 1, 3: 2, 5: 1, 13: 1, 23: 2, 211: 1})
    A, phi = data(3)
    z = primitive_lift(3, p, 6)
    roots = [pow(z, i, mod) for i in (1, 2, 4, 5, 7, 8)]
    y = next(r for r in roots if value(A, r, p) == value(A, pow(r, -1, p), p))
    A[0] *= 1+((p**4-value(A, y, mod))*pow(A[0], -1, mod) % mod)
    d = {r: valuation(value(A, r, mod), p, 6) for r in roots}
    assert sorted(d.values()) == [0, 0, 0, 0, 1, 4]
    for b in (0, 1, 2):
        W = [1] if not b else [p**b-(y % p**(b+1)), 1]
        B = mul(A[::-1], mul(W, W))
        J = gcd(*(resultant(phi, plus(A, B, j)) for j in range(10)))
        left = gcd(*(resultant(A, plus(B, mul(phi, phi), j)) for j in range(10)))
        for l in (2, 3, 5, 7):
            while J % l == 0:
                J //= l
            while left % l == 0:
                left //= l
        assert left == J**2
        assert valuation(J, p, 6) == 2+min(3, 2*b)
    print("shifted inverse pair", p, "depths 4,1, signed clips 0,2,3")


def test_height(q, a, factors):
    A, phi = data(q)
    n = q*q
    p = sum(a**(q*j) for j in range(q))
    certify_prime(p, factors)
    assert p % n == 1 and pow(a, n, p) == 1 and pow(a, q, p) != 1
    assert resultant(phi, [-a, 1]) == p
    assert resultant(A, [-a, 1]) < p*p
    assert sum(c*c for c in A) * (a*a+1)**n < p**4
    assert value(A, a, p) != 0
    print("height", q, a, p, value(A, a, p))


if __name__ == "__main__":
    print(platform.python_version())
    test_signed()
    for p, factors in [
        (19, {2: 1, 3: 2}), (101, {2: 2, 5: 2}),
        (1531, {2: 1, 3: 2, 5: 1, 17: 1}),
        (113564970051005791, {2: 1, 3: 2, 5: 1, 22013: 1, 57322173287: 1}),
        (4572551, {2: 1, 5: 2, 109: 1, 839: 1}),
        (19970551, {2: 1, 3: 4, 5: 2, 4931: 1}),
    ]:
        certify_prime(p, factors)
    for q, p in [(3, 1531), (3, 113564970051005791), (5, 4572551), (5, 19970551)]:
        print("actual", q, p, test_pencil(q, p, 0, 1))
    for q, p in [(3, 19), (5, 101)]:
        print("shifted", q, p, [test_pencil(q, p, d, b)
                                for d, b in [(1, 1), (2, 1), (3, 1), (4, 1),
                                             (4, 2), (5, 1), (6, 3), (7, 4)]])
    test_height(5, 22, {2: 5, 5: 2, 11: 5, 23: 1, 97: 1, 181: 1, 401: 1, 150901: 1, 224071: 1})
    test_height(7, 5, {2: 1, 3: 2, 5: 7, 7: 2, 29: 1, 31: 1, 43: 1, 127: 1, 379: 1,
                       449: 1, 7603: 1, 519499: 1})
