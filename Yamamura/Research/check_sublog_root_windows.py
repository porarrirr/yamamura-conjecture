"""Exact local signs in a strict-Q3 window. Standard library only."""

from math import gcd, isqrt

START = (319 << 602) + 1
SIZE = 128
LIMIT = 500_000


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return (p for p in range(5, limit + 1) if sieve[p])


def band(p, low, high):
    """Check the same leading digit 2 on the entire degree interval."""
    power = p
    while power * p <= low:
        power *= p
    return 2 * power < low and high < 3 * power


def signs(p, roots):
    return [pow(3 * (1 + pow(2, (m*m) % (p-1), p)), (p-1)//2, p)
            for m in roots]


def insert(basis, vector):
    while vector:
        i = vector.bit_length() - 1
        if i not in basis:
            basis[i] = vector
            return True
        vector ^= basis[i]
    return False


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Every prime divisor has order of 3 divisible by 2^602.
    assert pow(3, (START-1)//2, START) == START-1
    assert (1 << 602)**2 > START
    roots = range(START, START+2*SIZE, 2)
    low, high = roots[0]**2, roots[-1]**2
    assert 6 * 2**1220 < 4 * low <= 4 * high < 7 * 2**1220
    # A single directly checkable detector for the prime root.
    assert 1291 in primes(1291)
    assert 2 * 1291**118 < low < 3 * 1291**118
    assert low % 1290 == 619 and pow(2, low, 1291) == 848
    assert 3 * (1 + 848) % 1291 == 1256
    assert pow(1256, 645, 1291) == 1290
    basis, pivots, periods = {}, [], []
    counts = [0] * SIZE
    total = usable = 0
    for p in primes(LIMIT):
        if p % 8 != 3 or not band(p, low, high):
            continue
        total += 1
        column = signs(p, roots)
        if 0 in column:
            continue
        usable += 1
        assert all(c in (1, p-1) for c in column)
        bits = [int(c == p-1) for c in column]
        counts = [x+y for x, y in zip(counts, bits)]
        if insert(basis, sum(b << i for i, b in enumerate(bits))):
            pivots.append(p)
        half = (p-1)//2
        if (gcd(half, 3*5*7*11*13) == 1 and
                all(gcd(half, d) == 1 for d in periods)):
            periods.append(half)
    print(f"aligned={total}, nonzero={usable}, rank={len(basis)}, "
          f"coprime half-periods={len(periods)}")
    print(f"negative signs per root: {min(counts)}..{max(counts)}, "
          f"at prime start={counts[0]}, last pivot prime={pivots[-1]}")
    assert len(basis) == SIZE
    assert (total, usable) == (347, 332)
    assert (min(counts), max(counts), counts[0]) == (140, 190, 170)


if __name__ == "__main__":
    main()
