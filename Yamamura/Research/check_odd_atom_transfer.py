"""Check one cross-degree independence certificate. See odd-atom-transfer.md."""

from functools import cache
from math import gcd, isqrt, prod

from sympy import factorint, integer_nthroot, isprime

LOW = 6 << 128
HIGH = 7 << 128
COUNT = 32
START = isqrt(LOW) + 1
ROOTS = tuple(range(START | 1, (START | 1) + 2 * COUNT, 2))
POWER = 6
CUTOFF = 10_000


@cache
def certify(p):
    # Lucas's criterion. isprime is used only as a candidate filter.
    if p < 10_000:
        assert p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
        return
    factors = factorization(p - 1)
    for q in factors:
        for a in range(2, 1000):
            if pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1) // q, p) - 1, p) == 1:
                break
        else:
            raise ValueError((p, q))


def factorization(n):
    factors = {int(p): int(e) for p, e in factorint(n).items()}
    assert all(e > 0 and 1 < p <= n for p, e in factors.items())
    assert prod(p**e for p, e in factors.items()) == n
    for p in factors:
        certify(p)
    return factors


def divisors(m):
    result = {1}
    for p, e in factorization(m).items():
        result = {u * p**i for u in result for i in range(2 * e + 1)}
    result.remove(1)
    return result


def primes(lo, hi):
    sieve = bytearray(b'\x01') * (hi + 1)
    sieve[:2] = b'\x00\x00'
    for d in range(2, isqrt(hi) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes(1 + (hi - d*d) // d)
    return (p for p in range(lo, hi + 1) if sieve[p])


def common(band):
    lo = int(integer_nthroot(HIGH // (band + 1), POWER)[0]) + 1
    hi = int(integer_nthroot(LOW // band, POWER)[0])
    for p in primes(lo, hi):
        assert band * p**POWER <= LOW and HIGH < (band + 1) * p**POWER
        yield p


def transition(i):
    # A prime with a smooth part in p-1 makes Lucas certificates inexpensive.
    lo, hi = ROOTS[i-1]**2 // 2, ROOTS[i]**2 // 2
    step = 1 << 50
    for p in range((lo // step + 1) * step + 1, hi + 1, step):
        if isprime(p):
            certify(p)
            assert p <= ROOTS[0]**2 <= ROOTS[i-1]**2 < 2*p <= ROOTS[i]**2 < 3*p
            yield p


def value(d, p):
    return 3 * (1 + pow(2, d % (p - 1), p)) % p


def rank_test(indices, candidates, entry):
    basis = {}
    skipped = 0
    columns = sorted(indices)
    for count, p in enumerate(candidates, 1):
        row = 0
        for d in columns:
            x = entry(d, p)
            if not x:
                skipped += 1
                break
            sign = pow(x, (p - 1) // 2, p)
            assert sign == 1 or sign == p - 1
            row = (row << 1) | (sign == p - 1)
        else:
            while row:
                pivot = row.bit_length()
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
            if len(basis) == len(columns):
                return count, skipped, p
    raise ValueError((len(basis), len(columns)))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to check certificates")
    assert LOW <= ROOTS[0]**2 < ROOTS[-1]**2 < HIGH
    groups = [divisors(m) for m in ROOTS]
    all_d = set().union(*groups)
    print("roots, occurrences, distinct", ROOTS[0], ROOTS[-1], sum(map(len, groups)), len(all_d))
    # All small-prime twists disappear on the first band.
    small = list(primes(2, CUTOFF))
    print("first band", len(small), rank_test(small, common(1), lambda q, p: q))
    # V_d is the cumulative product over nontrivial divisors of d.
    print("second band", len(all_d), rank_test(all_d, common(2), value))
    seen = set()
    repeated = cuts = rows = skipped = 0
    for i, group in enumerate(groups):
        old = group & seen
        if old:
            size, skip, last = rank_test(old, transition(i), value)
            print("cut", i, len(old), size, skip, last)
            repeated += len(old)
            cuts += 1
            rows += size
            skipped += skip
        seen.update(group)
    assert repeated + len(all_d) == sum(map(len, groups))
    assert (len(small), len(all_d), repeated, cuts) == (1229, 4240, 66, 19)
    print("cut totals", repeated, cuts, rows, skipped)


if __name__ == "__main__":
    main()
