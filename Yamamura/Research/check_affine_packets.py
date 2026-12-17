"""Check complete sign patterns of twelve cumulative conductor products.

Each column uses the polynomial of the same degree n. For odd d | n and
2p² <= n < 3p² its local class is the geometric sum G_d(-2).
"""
from collections import Counter
from itertools import product
from math import isqrt


def primes(lo, hi):
    flags = bytearray([1]) * (hi + 1)
    for i in range(2, isqrt(hi) + 1):
        if flags[i]:
            flags[i * i::i] = bytes((hi - i * i) // i + 1)
    return (p for p in range(max(2, lo), hi + 1) if flags[p])


def geometric(d, p):
    # Advance the power and sum for a prefix of the binary expansion of d.
    power, total = 1, 0
    for bit in bin(d)[2:]:
        total = total * (1 + power) % p
        power = power * power % p
        if bit == "1":
            total = (total + power) % p
            power = -2 * power % p
    return total


def jacobi(a, p):
    answer = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if p % 8 in (3, 5):
                answer = -answer
        if a % 4 == p % 4 == 3:
            answer = -answer
        a, p = p % a, a
    return answer if p == 1 else 0


def check(x, expected):
    m = x * (x + 2)
    n = m * m
    assert m >= 1284239 and m % 2 and n >> (n.bit_length() - 3) == 6
    divisors = [a * (x + c) for a, c in product((1, 3, 5, 7), (0, 2))]
    divisors += [3, 5, n // 3, n]
    assert len(set(divisors)) == 12 and all(d > 1 and n % d == 0 for d in divisors)
    lo, hi = isqrt(n // 3) + 1, isqrt(n // 2)
    counts = Counter()
    singular = 0
    representatives = {}
    for p in primes(lo, hi):
        assert 2 * p * p <= n < 3 * p * p
        mask = 0
        for i, d in enumerate(divisors):
            v = pow(3 * (1 + pow(2, d, p)), (p - 1) // 2, p)
            if v == 0:
                singular += 1
                break
            assert v in (1, p - 1)
            mask |= (v == p - 1) << i
        else:
            counts[mask] += 1
            representatives.setdefault(mask, p)

    assert len(representatives) == 2**12
    for mask, p in representatives.items():
        for i, d in enumerate(divisors):
            assert jacobi(geometric(d, p), p) == 1 - 2 * ((mask >> i) & 1)
    observed = sum(counts.values()), singular, min(counts.values()), max(counts.values())
    assert observed == expected
    print(f"x={x} m={m} n={n} primes=[{lo},{hi}] counts={observed} "
          f"patterns={len(counts)} only_final_negative={representatives[1 << 11]}")


if __name__ == "__main__":
    check(2275, (44712, 12, 2, 24))
    check(3255, (87439, 0, 7, 38))
