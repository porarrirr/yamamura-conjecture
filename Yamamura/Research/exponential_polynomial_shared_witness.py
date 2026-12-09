"""Exact finite checks; standard library only, no floating-point band decisions."""
from math import gcd, isqrt, lcm


def isprime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def character(n, p):
    assert p > 3
    u = (n % p) * (pow(2, n, p) + 1) * pow(3, -1, p) % p
    return pow(u, (p - 1) // 2, p)


def leading_band(n, p):
    lo, hi = 0, n.bit_length()
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pow(p, mid) <= n:
            lo = mid
        else:
            hi = mid
    return lo, n // pow(p, lo)


def order(a, m):
    assert gcd(a, m) == 1
    x, d = a % m, 1
    while x != 1:
        x, d = x * a % m, d + 1
    return d


def main():
    families = [
        (5, [(9, lambda t: t*t)]),
        (9, [(25, lambda t: t*t+t)]),
        (9, [(121, lambda t: t), (9, lambda t: t*t)]),
        (21, [(9, lambda t: t*t+t+3*t**3)]),
    ]
    p = 29
    assert isprime(p)
    for c, terms in families:
        assert c % 4 == 1 and c >= 5 and c % p
        assert character(c, p) == p-1
        assert all(b % 4 == 1 and b % p and gcd(b, p-1) == 1 for b, _ in terms)
        period = lcm(*(order(b, p-1) for b, _ in terms),
                     *(order(b, p) for b, _ in terms))
        short = lcm(*(order(b, p-1) for b, _ in terms))
        assert all(isqrt(b)**2 == b for b, _ in terms)
        checks, hits, first = 0, 0, None
        for t in range(0, 61, short):
            n = c
            for b, f in terms:
                n *= b**f(t)
            assert n % (p-1) == c % (p-1)
            assert character(n, p) == p-1
            e, m = leading_band(n, p)
            checks += 1
            if e >= 1 and m == 2:
                hits += 1
                if first is None:
                    first = t
        print('c, bases, full-period, short-period, checks, hits, first:',
              c, [b for b, _ in terms], period, short, checks, hits, first)
        assert hits > 0
    M = 3*5*11*19
    r = 2*M-1
    assert r % 4 == 1 and r % M == M-1
    count = 0
    for j in range(100):
        q = r + 4*M*j
        if not isprime(q):
            continue
        assert gcd(q-1, 3*5*11) == 1
        assert all(character(n, q) == q-1 for n in (5,9))
        count += 1
    print('CRT progression primes checked:', count, 'modulus:', 4*M, 'residue:', r)
    assert count > 0
    # Counterexample to preserving only N mod p-1 with nonsquare bases.
    assert 85 % (p-1) == 1 and order(85, p) == 28
    assert character(5, p) == p-1
    for t, expected in [(12, (16, 2, p-1)), (15, (20, 2, 1))]:
        n = 5*85**t
        assert n % (p-1) == 5
        assert (*leading_band(n, p), character(n, p)) == expected
        print('n=5*85^t: t,e,band,Euler residue:', t, *expected)


if __name__ == '__main__':
    main()
