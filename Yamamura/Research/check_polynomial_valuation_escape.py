#!/usr/bin/env python3
"""Exact finite controls for the degree-budget obstruction (stdlib only)."""
from math import isqrt, prod


def primes(n):
    flag = bytearray(b"\x01") * (n + 1)
    flag[:2] = b"\x00\x00"
    for k in range(2, isqrt(n) + 1):
        if flag[k]:
            flag[k*k::k] = b"\x00" * ((n-k*k)//k+1)
    return [i for i, a in enumerate(flag) if a]


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def gcd_degree(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            j = len(a) - len(b)
            k = a[-1] * inv % p
            for i, v in enumerate(b):
                a[i+j] = (a[i+j] - k*v) % p
            trim(a)
        a, b = b, a
    return len(a)-1


def height(n, p):
    w = 1
    while w*p <= n:
        w *= p
    return w


def harmonic_band(n, p):
    return [0] + [pow(j, -1, p) for j in range(1, n//height(n, p)+1)]


def phi(q, j):
    w = q**(j-1)
    f = [0]*(w*(q-1)+1)
    f[::w] = [1]*q
    return f


def folded_full(n, p, q, j):
    # Direct normalized inverse coefficients, modulo X^(q^j)-1.
    w = height(n, p)
    m = q**j
    a = [0]*m
    for l in range(1, n+1):
        r, s = l, 1
        while not r % p:
            r //= p
            s *= p
        a[l % m] = (a[l % m] + (w//s)*pow(r, -1, p)) % p
    a[0] = (a[0]+w) % p
    return a


def main():
    pp = primes(1000)
    rows = direct = singular = upper = 0
    first = {}
    for q in pp[1:]:
        if q > 97:
            break
        for p in pp[1:]:
            if p > 167 or p > q*q:
                break
            if p == q:
                continue
            band = harmonic_band(q*q, p)
            for j in [1, 2]:
                f = phi(q, j)
                d = gcd_degree(f, band, p)
                if d:
                    singular += 1
                    upper += j == 2
                    first.setdefault(j, (q, p, len(band)-1, d))
                    assert any(pow(p, k, q**j) == 1 for k in range(1, len(band)-1))
                    assert d % next(k for k in range(1, len(band)-1)
                                    if pow(p, k, q**j) == 1) == 0
                if q <= 29:
                    assert d == gcd_degree(f, folded_full(q*q, p, q, j), p)
                    direct += 1
                rows += 1
    assert singular
    # Separate positive upper-conductor test: primitive ninth root in F_19.
    u = 4
    assert pow(u, 9, 19) == 1 and pow(u, 3, 19) != 1
    assert gcd_degree(phi(3, 2), [(-u) % 19, 1], 19) == 1
    assert (19-1) % 9 == 0
    print(f"{rows} band gcds, {direct} independent full reductions, {singular} singular rows ({upper} upper)")
    print("first by conductor power:", first)

    # Exact budget checks, using powers and a product of distinct exceptional prime roots.
    budgets = nonempty = 0
    for k in range(8, 41):
        x = 1 << k
        b = isqrt(isqrt(isqrt(x)))  # a deliberately independent small test bank
        # Compute floor(x^(1/6)) without floats.
        while (b+1)**6 <= x:
            b += 1
        while b**6 > x:
            b -= 1
        pps = primes(b)
        support = prod(p**f-1 for p in pps for f in range(1, p-1))
        q_lo = isqrt((3*x-1)//2)+1
        q_hi = isqrt((7*x-1)//4)
        # Only sample portions for high k: exact proof does not use coverage.
        roots = [q for q in primes(min(q_hi, 10000)) if q >= q_lo]
        bad = [q for q in roots if any(pow(p, f, q) == 1 for p in pps
                                      for f in range(1, p-1))]
        assert support % prod(bad) == 0
        assert prod(bad) >= q_lo**len(bad)
        budgets += 1
        nonempty += bool(roots)
    print(f"{budgets} exact product-budget controls ({nonempty} with sampled prime roots)")


if __name__ == "__main__":
    main()
