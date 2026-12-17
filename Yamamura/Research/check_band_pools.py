"""Small exact tests for the two prime pools, inverse signs and fixed signs.

Run from the repository root with Python 3.12, standard library only.
These tests do not establish the analytic estimates.
"""

from collections import Counter
from functools import cache
from math import gcd, isqrt, lcm, prod


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    sign = 1
    while a:
        while not a % 2:
            a //= 2
            if n % 8 in (3, 5):
                sign *= -1
        if a % 4 == n % 4 == 3:
            sign *= -1
        a, n = n % a, a
    return sign if n == 1 else 0


def primes(n):
    # All primes up to and including n.
    for i in range(2, n + 1):
        if all(i % p for p in range(2, int(i**0.5) + 1)):
            yield i


def divisors(qs):
    ds = [1]
    for q in qs:
        ds.extend([q * d for d in ds])
    return ds


@cache
def cyclotomic(qs, a):
    num, den = 1, 1
    for e in divisors(qs):
        if sum(e % q != 0 for q in qs) % 2:
            den *= 1 - a**e
        else:
            num *= 1 - a**e
    v, rem = divmod(num, den)
    assert rem == 0 and v > 1
    return v


def orders(limit):
    ps = list(primes(limit))
    for d in range(5, limit + 1, 2):
        qs = tuple(q for q in ps if d % q == 0)
        if 3 in qs or prod(qs) != d:
            continue
        if any(pow(a, d // q, q) == 1 for q in qs for a in (-2, 2)):
            continue
        yield d, qs


def inverse_sign(n, d):
    return 1 if d == 1 or 2 * pow(n, -1, d) <= d else -1


def predicted(qs, n):
    active = [q for q in qs if n % q]
    r = active.pop()
    result = 1
    for e in divisors(active):
        result *= inverse_sign(n, r * e) * inverse_sign(n, e)
    inactive = [q for q in qs if not n % q]
    for h in divisors(inactive):
        if h > 1:
            result *= jacobi(r, (1 + 2**h) // 3) ** (1 << len(active))
    return result


def check_orders():
    counts = Counter()
    for d, qs in orders(1000):
        counts["orders"] += 1
        relaxed = any((v - 1) % q == 0 for q in qs for v in qs)
        counts["relaxed_orders"] += int(relaxed)
        pos = cyclotomic(qs, 2)
        neg = cyclotomic(qs, -2)
        assert pos % 12 == 7 and jacobi(6, pos) == -1
        for a, v in ((2, pos), (-2, neg)):
            assert pow(a, d, v) == 1
            assert all(gcd(pow(a, d // q, v) - 1, v) == 1 for q in qs)
        for n in range(1, 2 * d, 2):
            if n == d:
                assert jacobi(3 * (pow(2, n, pos) + 1), pos) == -1
                assert jacobi(3 * (pow(2, n, neg) + 1), neg) == 0
            else:
                test = jacobi(3 * (pow(2, n, neg) + 1), neg)
                assert test == predicted(qs, n)
                counts["active_tests"] += 1
                counts["mixed_tests"] += int(gcd(d, n) > 1)
                counts["relaxed_tests"] += int(relaxed)
    print(dict(counts))


def check_bands():
    # For finite tests, only take pools with a known witness below 5000.
    ps = list(primes(5000))
    pools = {}
    owners = {}
    for d, qs in orders(150):
        for a in (2, -2):
            v = cyclotomic(qs, a)
            pool = [p for p in ps if v % p == 0]
            for p in pool:
                assert p not in owners
                owners[p] = d, a
            pools[d, a] = pool

    large = prod(q for q in primes(149) if q >= 5)
    for c in (1, 5 * 7 * 11, large):
        hits = Counter()
        for t in range(1, 129):
            n = (c * 3**t) ** 2
            for (d, a), pool in pools.items():
                if (a == 2) != (c % d == 0):
                    continue
                for p in pool:
                    if jacobi(3 * (1 + pow(2, n, p)), p) != -1:
                        continue
                    q = p
                    while q * p <= n:
                        q *= p
                    if 2 * q <= n < 3 * q:
                        assert pow(3 * (1 + pow(2, n, p)), (p-1)//2, p) == p - 1
                        hits[a] += 1
        print("c =", c, "band hits by base", dict(hits))
        assert hits[2] > 0 or c == 1
        assert hits[-2] > 0 or c == large


def check_fixed_signs():
    # Test the local conclusion of (8), independently of the sieve estimates.
    pool = []
    for p in range(7, 10**6, 72):
        if pow(2, (p - 1) // 3, p) != 1:
            continue
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        s = (p - 1) // 6
        if any(s % (d * d) == 0 for d in range(2, isqrt(s) + 1)):
            continue
        assert pow(2, s, p) == 1 and pow(6, (p - 1) // 2, p) == p - 1
        pool.append((p, s))
    c = lcm(*(s for _, s in pool))
    assert c % 2 == 1 and c % 3 != 0
    counts = [0] * 128
    for p, s in pool:
        assert c % s == 0
        # Find the highest power at the start by integer binary search.
        lo, hi = 0, 2 * c.bit_length()
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if p**mid <= c*c:
                lo = mid
            else:
                hi = mid
        q = p**lo
        n = c*c
        for i in range(len(counts)):
            n *= 9
            while q*p <= n:
                q *= p
            if q >= p and 2*q <= n < 3*q:
                counts[i] += 1
    print("fixed signs:", len(pool), "bits:", c.bit_length(),
          "min/max/total hits:", min(counts), max(counts), sum(counts))
    assert (len(pool), min(counts), max(counts), sum(counts)) == (992, 18, 49, 4085)


if __name__ == "__main__":
    check_orders()
    check_bands()
    check_fixed_signs()
