"""Finite controls for §4 of research/strategies/upper-square-root-energy.md."""

from collections import Counter
from math import lcm


def factors(n):
    """Return (prime, full prime power) pairs in increasing order of the prime."""
    result = []
    d = 3
    while d * d <= n:
        if n % d == 0:
            power = 1
            while n % d == 0:
                power *= d
                n //= d
            result.append((d, power))
        d += 2
    if n > 1:
        result.append((n, n))
    return result


def exponent(pairs):
    """Carmichael exponent of the square, for odd input."""
    return lcm(*(power**2 // p * (p - 1) for p, power in pairs))


def choose(m, entries, lam):
    if len(entries) <= 2:
        return m, "one or two"
    if lam**55 >= m**72:
        return m, "full"
    (_, a), (r2, b), (r3, _) = entries
    if a**5 <= m:
        return m // a, "small first"
    if (r3 - 1) % r2:
        return m // a, "coprime"
    return m // b, "middle"


def check(stop=1_000_001):
    counts = Counter()
    for m in range(3, stop + 1, 2):
        entries = factors(m)
        k = len(entries)
        if k > 3:
            continue
        lam = exponent(entries)
        # (5), before the upper estimate on phi.
        e = 2**k - 1
        assert (2 * lam)**e >= m**(e + 1), m
        q, branch = choose(m, entries, lam)
        assert q > 1 and m % q == 0, m
        # (8) with explicit constant 1/4. Integer powers avoid rounding.
        assert (4 * exponent(factors(q)))**55 >= m**2 * max(m**55, q**70), (m, q)
        counts[branch] += 1
    print(sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    check()
