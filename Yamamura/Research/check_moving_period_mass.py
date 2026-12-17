"""Exact CRT period counts with the actual moving Band-2 endpoints in a full Q3 block."""

from collections import Counter
from functools import cache
from math import gcd, isqrt, lcm

from sympy import factorint, primerange

SMALL = 500
LIMIT = 60_000
K = 7777
M = lcm(*range(1, SMALL + 1))


def first(bound):
    """Least j with (1+M*j)^2 >= bound on the positive branch."""
    j = (isqrt(bound - 1) + M - 1) // M
    assert (1+(j-1)*M)**2 < bound <= (1+j*M)**2
    return j


def windows():
    lower, upper = 6 << K, 7 << K
    begin, end = first(lower), first(upper)
    spans = {}
    for p in primerange(SMALL+1, LIMIT+1):
        # Largest e with 2*p^e below the upper endpoint. Since
        # 3*p^(e-1) < 7*2^K * 3/(2*p) < 6*2^K, only e can occur.
        a, b = 1, upper.bit_length()
        while a + 1 < b:
            mid = (a+b)//2
            if 2*p**mid < upper:
                a = mid
            else:
                b = mid
        power = p**a
        assert 2*power < upper <= 2*power*p and 3*(power//p) < lower
        lo = max(begin, first(2*power))
        hi = min(end, first(3*power))
        if lo < hi:
            assert 2*power <= (1+lo*M)**2 <= (1+(hi-1)*M)**2 < 3*power
            spans[p] = (lo, hi)
    return begin, end, spans


@cache
def signs(p):
    period = (p-1)//gcd(M, p-1)
    table = bytearray(period)
    for j in range(period):
        exponent = pow(1+(M % (p-1))*j, 2, p-1)
        a = pow(3*(1 + pow(2, exponent, p)), (p-1)//2, p)
        assert a in (0, 1, p-1)
        table[j] = int(a == p-1)
    # Independently advance 2^((1+M*j)^2) by its multiplicative differences.
    # Check membership in the set of squares, including zero.
    squares = {i*i % p for i in range((p+1)//2)}
    x, step, shift = 2, pow(2, M*M+2*M, p), pow(2, 2*M*M, p)
    for entry in table:
        assert entry == (3*(1+x) % p not in squares)
        x, step = x*step % p, step*shift % p
    assert table[0] == 0 and x == 2
    return table


@cache
def histogram(group):
    period = max(len(signs(p)) for p in group)
    assert all(period % len(signs(p)) == 0 for p in group)
    tables = [signs(p) for p in group]
    h = Counter(sum(row[j % len(row)] for row in tables) for j in range(period))
    return sorted(h.items())


def distribution(primes):
    groups = {}
    for p in primes:
        factors = factorint(len(signs(p)))
        assert len(factors) <= 1
        if factors:
            groups.setdefault(next(iter(factors)), []).append(p)
    counts = [1]
    for group in groups.values():
        row = histogram(tuple(group))
        out = [0]*(len(counts)+row[-1][0])
        for i, c in enumerate(counts):
            for j, w in row:
                out[i+j] += c*w
        counts = out
    period = lcm(*(len(signs(p)) for p in primes))
    assert 0 < counts[0] and sum(counts) == period
    return period, counts


def check():
    assert LIMIT < SMALL**2
    begin, end, spans = windows()
    cuts = sorted({begin, end, *(e for bounds in spans.values() for e in bounds)})
    totals = {0: [0, 0], 9: [0, 0], 19: [0, 0], 29: [0, 0]}
    sizes, lengths, powers = [], [], []
    for lo, hi in zip(cuts, cuts[1:]):
        active = [p for p, (a, b) in spans.items() if a <= lo < b]
        assert all(hi <= spans[p][1] for p in active)
        period, hist = distribution(active)
        cycles, rem = divmod(hi-lo, period)
        sizes.append(len(active))
        lengths.append(period.bit_length())
        powers.append(cycles.bit_length()-1)
        for threshold, pair in totals.items():
            hits = sum(hist[:threshold+1])
            pair[0] += cycles*hits + max(0, rem-(period-hits))
            pair[1] += cycles*hits + min(rem, hits)
    print("table entries", sum(len(signs(p)) for p in spans))
    print("bits of M and population", M.bit_length(), (end-begin).bit_length())
    print("primes, cells", len(spans), len(cuts)-1)
    print("active, period bits, min floor log2 cycles",
          (min(sizes), max(sizes)), (min(lengths), max(lengths)), min(powers))
    for threshold, (lower, upper) in totals.items():
        # The proportion lies strictly between 2^(-b-1) and 2^(-b).
        assert 0 < lower <= upper < end-begin
        b = ((end-begin)//upper).bit_length()-1
        assert b == {0: 99, 9: 58, 19: 32, 29: 16}[threshold]
        assert upper << b < end-begin < lower << (b+1)
        print("at most", threshold, "negatives: exponent", b, "lower bits",
              lower.bit_length(), "gap bits", (upper-lower).bit_length())


if __name__ == "__main__":
    check()
