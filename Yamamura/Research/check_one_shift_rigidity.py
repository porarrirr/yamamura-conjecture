"""Exact controls for the digit test and its incidence count, using Python 3."""

from collections import Counter, defaultdict
from math import isqrt, prod

TOP = 50_000_000
BASE = 319 << 4096
LAYERS = {2: range(3, 7), 3: range(0, 4), 5: range(0, 3), 7: range(0, 2)}


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p:n + 1:p] = bytes(len(range(p * p, n + 1, p)))
    return sieve


def common_exponent(p):
    """Find e by integer inequalities on the full root interval."""
    x = BASE * BASE
    a = p.bit_length()
    lo, hi = 0, x.bit_length() // (a - 1) + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 2 * p**mid <= x:
            lo = mid
        else:
            hi = mid
    return lo if (101 * BASE)**2 < 3 * 100**2 * p**lo else 0


def products(qs, limit, start=0, u=1, fs=()):
    for j in range(start, len(qs)):
        q = qs[j]
        if q*u > limit:
            break
        factors = fs + (q,)
        if fs:
            yield q*u, factors
        yield from products(qs, limit, j+1, q*u, factors)


def banks(sieve, qs):
    table = defaultdict(list)
    for r, layers in LAYERS.items():
        for i in layers:
            k = (4 if r == 2 else 2 * r) * r**i
            for u, fs in products(qs, (TOP-1)//k):
                p = 1 + k*u
                if not sieve[p] or (r == 2 and p % 3 != 2):
                    continue
                b = u if r == 2 else 2 * u
                z = pow(2, r**i * b, p)
                if pow(z, r, p) != 1 or pow(3 * (2*z + 1), p//2, p) != p - 1:
                    continue
                assert z != 1 and (r != 2 or z == p - 1)
                if e := common_exponent(p):
                    table[r, i, b % r].append((p, e, b, z, fs))
    return table


def crt_root(qs, omitted):
    """Force exact low digits, alternating +/-1, and the factor 11."""
    data = [(32, 17), (27, 10), (25, 6), (49, 8), (11, 0)]
    data.extend((q, 0 if q in omitted else (-1)**j) for j, q in enumerate(qs))
    M = prod(d for d, _ in data)
    a = sum(t * (M//d) * pow(M//d, -1, d) for d, t in data)
    m = BASE + (a - BASE) % M
    assert 100*m <= 101*BASE and m % 11 == 0 and m % 2 == 1
    assert all(m % d == t % d for d, t in data)
    n = m*m
    assert n >> (n.bit_length() - 3) == 6
    return m


def check(table, qs, omitted):
    m = crt_root(qs, omitted)
    n = m*m
    seen = {q for q in qs if (n-1) % q}
    assert seen == omitted
    hits = set()
    counts = []
    for r, layers in LAYERS.items():
        for i in layers:
            for s in range(1, r):
                rows = table[r, i, s]
                costs = Counter(q for *_, fs in rows for q in fs if q in seen)
                good = [row for row in rows if (n-1) % row[2] == 0]
                assert len(good) >= len(rows) - costs.total()
                counts.append(len(rows) - costs.total())
                if (n-1) % r**(i+1) != s*r**i:
                    continue
                for p, e, b, z, fs in good:
                    assert 2*p**e <= n < 3*p**e
                    assert (n-1) // (r**i * b) % r == 1
                    assert pow(2, n, p) == 2*z % p
                    assert pow(3 * (pow(2, n, p) + 1), p//2, p) == p - 1
                    hits.add(p)
                print((r, i, s), len(rows), costs.total(), len(good))
    print("all digits", len(counts), "minimum guaranteed", min(counts),
          "distinct matched witnesses", len(hits))
    return min(counts), len(hits)


if __name__ == "__main__":
    ps = primes(TOP)
    qs = [q for q in range(13, 2004) if ps[q]]
    table = banks(ps, qs)
    print("primes", sum(ps), "factors", len(qs), "rows", sum(map(len, table.values())))
    assert len(qs) == 299 and len(table) == 36
    assert sum(map(len, table.values())) == 1276
    full = check(table, qs, set())
    partial = check(table, qs, {13, 17, 19})
    assert full == (3, 73) and partial == (2, 52)
