"""Exact contact checks for #871. Requires python-flint 0.9.0."""
from math import isqrt, lcm
from flint import fmpz_poly, nmod_poly


def primes(n):
    sieve = bytearray(b'\1') * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(n // p - p + 1)
    return (p for p in range(2, n + 1) if sieve[p])


def check(r, s):
    """Count primes, (x,e) hits, (x,d) hits and common hits (x,e,d).

    The last two counts split according to whether e² divides d.
    This checks divisibility, not valuation parity.
    """
    m = r * s
    n = m * m
    ds = sorted(r**a * s**b for a in range(3) for b in range(3))
    squares = [d for d in ds if d % r**2 == 0 or d % s**2 == 0]
    checked = prime_hits = square_hits = same = other = 0
    for x in primes(n):
        if m % x == 0:
            continue
        checked += 1
        j = n // x
        while j >= x:
            j //= x
        if j == 1:
            continue  # H_1 has no nonzero root
        z = nmod_poly([0, 1], x)
        h = nmod_poly([pow(i, -1, x) for i in range(1, j+1)], x)  # H_j / Z
        g = h.gcd(z.pow_mod(n, h) - 1)
        if g.is_one():
            continue
        # X^n - 1 is squarefree. Subtract the proper-divisor root sets.
        count = {}
        for d in ds:
            all_roots = g.gcd(z.pow_mod(d, g) - 1).degree()
            count[d] = all_roots - sum(c for k, c in count.items() if d % k == 0)
            assert count[d] >= 0
            if d > 1 and count[d]:
                u = next(i for i in range(1, j) if pow(x, i, d) == 1)
                assert count[d] % u == 0
        assert sum(count.values()) == g.degree()
        for d in squares:
            if count[d]:
                square_hits += 1
                for t in (r, s):
                    if d % t**2 == 0:
                        assert pow(x, t-1, t**2) == 1
        for e in (r, s):
            assert (count[e] + count[1])**4 < 65536 * e**2 * j
            if not count[e]:
                continue
            prime_hits += 1
            u = next(i for i in range(1, e) if pow(x, i, e) == 1)
            L = lcm(*range(1, j+1))
            H = fmpz_poly([0] + [L // i for i in range(1, j+1)])
            R = abs(fmpz_poly.cyclotomic(e).resultant(H))
            assert R > 0 and R % x**u == 0
            for d in squares:
                if count[d]:
                    if d % e**2 == 0:
                        same += 1
                    else:
                        other += 1
    return checked, prime_hits, square_hits, same, other


if __name__ == "__main__":
    print("r s primes prime_hits square_hits same other")
    records = []
    for r, s in [(3, 5), (5, 7), (7, 11), (11, 13), (17, 23), (31, 43)]:
        records.append(check(r, s))
        print(r, s, *records[-1])
    print("total", *map(sum, zip(*records)))
