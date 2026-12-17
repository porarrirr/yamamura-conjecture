"""Exact second-band sign patterns for the two large layers of n=(cq)^2."""
from collections import Counter
from math import isqrt

from check_affine_packets import geometric, jacobi, primes
from check_many_factor_grid import prime, sign


def check(c, q):
    m = c * q
    n = m * m
    assert q > c**2 and prime(q) and m % 2 and m >= 1284239
    assert n >> (n.bit_length() - 3) == 6
    small = [d for d in range(1, c**2 + 1) if c**2 % d == 0]
    indices = sorted(d * q**e for e in (0, 1, 2) for d in small if e or d > 1)
    assert len(set(indices)) == 3 * len(small) - 1 and indices[-1] == n
    assert all(n % d == 0 for d in indices)
    lo, hi = isqrt(n // 3) + 1, isqrt(n // 2)
    counts = Counter()
    representatives = {}
    singular = 0
    for p in primes(lo, hi):
        assert 2 * p**2 <= n < 3 * p**2
        values = [sign(v, p) for v in indices]
        if 0 in values:
            singular += 1
            continue
        # Triangular inversion from cumulative products to individual resultants.
        factors = {}
        for v, f in zip(indices, values, strict=True):
            for d, g in factors.items():
                if v % d == 0:
                    f *= g
            factors[v] = f
        mask = sum((v < 0) << i for i, v in enumerate(factors.values()))
        representatives.setdefault(mask, p)
        counts[mask >> (len(small) - 1)] += 1

    assert len(counts) == 2 ** (2 * len(small))
    for mask, p in representatives.items():
        for v in indices:
            value = 1
            for i, d in enumerate(indices):
                if v % d == 0 and (mask >> i) & 1:
                    value *= -1
            assert value == jacobi(geometric(v, p), p)
    # The sign rows span every column, including the small conductors.
    basis = {}
    for row in representatives:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    assert len(basis) == len(indices)
    result = (sum(counts.values()), singular, len(counts), min(counts.values()),
              max(counts.values()), len(basis))
    print(f"c={c} q={q} m={m} p=[{lo},{hi}] results={result} "
          f"all_column_words={len(representatives)}")
    if c == 1:
        print("counts ++,-+,+-,--", [counts[i] for i in range(4)])
    return result


if __name__ == "__main__":
    cases = [
        (1, 1816523, (16883, 0, 4, 4166, 4288, 2)),
        (3, 605509, (16883, 0, 64, 219, 304, 8)),
        (9, 201847, (16882, 1, 1024, 5, 29, 14)),
    ]
    for c, q, expected in cases:
        observed = check(c, q)
        assert observed == expected
