"""Recheck order-four candidates with integer arithmetic under CPython 3.12."""

from math import isqrt


def prime(k):
    return k >= 2 and all(k % i for i in range(2, isqrt(k) + 1))


def hits(q):
    n = q * q
    for a in range(q // 12, q // 8 + 2):
        p = 4 * a * q + 1
        if not (2 * p <= n < 3 * p):
            continue
        # The only possible negative-six classes with p = 1 mod 4.
        if p % 24 not in (13, 17) or p % 5 == 0:
            continue
        if pow(4, q, p) != p - 1:
            continue
        # Independent checks of primality, order, both individual symbols
        # and the full second-band witness.
        assert prime(p)
        assert pow(2, 4 * q, p) == 1 and pow(2, 4, p) != 1
        x, y = pow(2, q, p), pow(2, n, p)
        assert x * x % p == y * y % p == p - 1
        lower = (x + 1) * pow(3, -1, p) % p
        upper = (y + 1) * pow(x + 1, -1, p) % p
        assert pow(3 * (y + 1), (p - 1) // 2, p) == p - 1
        upper_negative = q % 4 == 3 and p % 24 == 13
        assert pow(upper, (p - 1) // 2, p) == (p - 1 if upper_negative else 1)
        assert pow(lower, (p - 1) // 2, p) == (1 if upper_negative else p - 1)
        yield p, upper_negative


def quarter(q):
    n = q * q
    unit = 1 << (n.bit_length() - 3)
    return 6 * unit <= n < 7 * unit


def check_mixed():
    def factors(n):
        f = {}
        t = 2
        while t * t <= n:
            while n % t == 0:
                f[t] = f.get(t, 0) + 1
                n //= t
            t += 1
        if n > 1:
            f[n] = 1
        return f

    count = 0
    for q, p in ((3, 13), (5, 41), (7, 113), (17, 137)):
        assert prime(p) and pow(4, q, p) == p - 1 and pow(6, (p - 1) // 2, p) == p - 1
        for a in (0, 1):
            m = (3 * (p ** q - 1) // 2 + q) * p ** a
            n = m * m
            assert m % q == 0 and m % (q * q) != 0 and m % 2 == 1
            assert 2 * p ** (2 * q + 2 * a) < n < 3 * p ** (2 * q + 2 * a)
            # Only small prime powers enter the divisor grids below.
            # They all divide the same degree, even when p divides m.
            d0 = 1
            for r in range(2, 250):
                if prime(r):
                    while n // d0 % r == 0:
                        d0 *= r
            divs = [1]
            for r, e in factors(d0).items():
                divs = [d * r ** j for d in divs for j in range(e + 1)]
            chi = lambda x: pow(x, (p - 1) // 2, p)
            atoms = {1: 3}
            for d in sorted(divs)[1:]:
                u = pow(2, d, p) + 1
                for f, v in atoms.items():
                    if d % f == 0:
                        u = u * pow(v, -1, p) % p
                assert u
                atoms[d] = u
                if d % q == 0:
                    assert chi(3 * (pow(2, d, p) + 1)) == chi(3) * chi(pow(2, (d + 1) // 2, p)) % p
                if d % (q * q) == 0:
                    assert chi(u) == (chi(2 ** ((q - 1) // 2)) if len(factors(d)) == 1 else 1)
                count += 1
            for b in divs:
                if b > 1 and b % q:
                    fs = factors(b)
                    want = chi(2 ** ((next(iter(fs)) - 1) // 2)) if len(fs) == 1 else 1
                    assert chi(atoms[b] * atoms[q * b]) == want
    print("mixed auxiliary conductors", count)


def main():
    check_mixed()
    roots = [q for q in range(3, 10001, 2) if prime(q)]
    test = [(q, p, upper) for q in roots for p, upper in hits(q)]
    result = (len(roots), sum(map(quarter, roots)), len(test),
              len({q for q, _, _ in test}), sum(quarter(q) for q, _, _ in test))
    assert result == (1228, 239, 46, 46, 16)
    print("roots, in quarter, hits, hit roots, hit roots in quarter", result)
    print("hits with negative upper symbol", sum(upper for _, _, upper in test))
    assert quarter(29) and not list(hits(29))
    assert list(hits(163)) == [(9781, True)]
    # Continue from the verified prefix until the first hit.
    q, p, upper = next((q, p, upper) for q in range(1284239, 1370001, 2)
                       if prime(q) and quarter(q) for p, upper in hits(q))
    assert (q, p, upper) == (1284739, 574514724977, False)
    print("first hit after prefix, prime, negative upper symbol", q, p, upper)
    n = 3 ** 48 * 5 ** 126
    assert 2 * 181 ** 49 < n < 3 * 181 ** 49
    assert n % 45 == 0 and pow(4, 45, 181) == 180
    assert pow(3 * (pow(2, n, 181) + 1), 90, 181) == 180


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    main()
