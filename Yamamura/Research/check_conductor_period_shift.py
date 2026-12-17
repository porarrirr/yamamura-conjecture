"""Exact checks for the fixed degree 3^44358. No floating point or primality oracle."""

from itertools import product
from math import isqrt, lcm


K = 44358
N = 3**K
WIDTH = 6
PERIOD = K - WIDTH
# p, e, ord_{p-1}(3), signs in exponent order 1,...,6
PROBES = (
    (644837, 3643, 198, "-++++-"),
    (495791, 3716, 4032, "+-+++-"),
    (5987, 5603, 24, "++-++-"),
    (3527, 5966, 168, "+++-+-"),
    (1931, 6441, 16, "++++--"),
    (47, 12657, 11, "+--+-+"),
)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def sign(a, p):
    x = pow(a, p // 2, p)
    assert x in (1, p - 1)
    return "+" if x == 1 else "-"


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def signs(p, shift):
    # Phi_{3^j}(x) = 1 + x^(3^(j-1)) + x^(2*3^(j-1)).
    # Direct indexing also checks the last block without the supplied period.
    a = pow(-2, 3**shift, p)
    result = ""
    for _ in range(WIDTH):
        result += sign(1 + a + a*a, p)
        a = pow(a, 3, p)
    return result


def second_band():
    assert K % 2 == 0 and N.bit_length() == 70306
    unit = 1 << (N.bit_length() - 3)
    assert 6 * unit <= N < 7 * unit
    assert lcm(*(t for _, _, t, _ in PROBES)) == PERIOD
    rows = []
    for j, (p, e, t, pattern) in enumerate(PROBES):
        assert prime(p) and p >= 5 and p % 3 == 2
        assert 2 * p**e <= N < 3 * p**e
        assert pow(3, t, p-1) == 1
        assert all(pow(3, i, p-1) != 1 for i in range(1, t) if t % i == 0)
        assert signs(p, 0) == signs(p, PERIOD) == pattern
        full = (1 - pow(-2, N, p)) * pow(3, -1, p)
        assert sign(full, p) == ("+" if j < WIDTH - 1 else "-")
        if j < WIDTH - 1:
            assert [i for i, x in enumerate(pattern) if x == "-"] == [j, WIDTH-1]
        rows.append(sum((x == "-") << i for i, x in enumerate(pattern)))
    assert rank(rows) == WIDTH
    # One choice of either the low or high representative in each column.
    pairs = [tuple(zip(signs(p, 0), signs(p, PERIOD))) for p, *_ in PROBES]
    for choice in product(range(2), repeat=WIDTH):
        matrix = [sum((pair[choice[i]] == "-") << i for i, pair in enumerate(row))
                  for row in pairs]
        assert rank(matrix) == WIDTH
    print(f"K={K} bits={N.bit_length()} period={PERIOD} mixed={2**WIDTH} rank={WIDTH}")
    print("full product signs +++++- (last prime 47)")


def small_support():
    # The parameter bound of #988. All u=3^i are tested until a>=2 alone
    # contradicts a(u+B)<2B^2. The candidates represent 1+a*3^j.
    bound = 3**(WIDTH - 1)
    candidates = []
    u, i = 1, 0
    while u + bound < bound**2:
        for a in range(2, bound, 2):
            if a % 3 and 2*a < u and a*(u + bound) < 2*bound**2:
                candidates.append((a, K - i))
        u, i = 3*u, i+1
    assert len(candidates) == 124
    trial = [p for p in range(2, 50001) if prime(p)]
    assert all(j >= 11 and 3**11 > trial[-1] for _, j in candidates)
    survivors = [(a, j) for a, j in candidates
                 if all((1 + a*pow(3, j, p)) % p for p in trial)]
    # Primality of survivors is neither claimed nor needed.
    assert len(survivors) == 12
    rows = []
    for p in trial:
        if p > 359:
            break
        if p < 5:
            continue
        # Integer binary search for the unique e with p^e <= N < p^(e+1).
        lo, hi = 0, N.bit_length()
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if p**mid <= N:
                lo = mid
            else:
                hi = mid
        if N < 2 * p**lo:
            assert lo > 0 and p**lo <= N
            rows.append(sum((sign(1 + a*pow(3, j, p), p) == "-") << i
                            for i, (a, j) in enumerate(survivors)))
    assert len(rows) == rank(rows) == len(survivors)
    print(f"candidates={len(candidates)} survivors={len(survivors)} "
          f"first-band rank={rank(rows)} above-degree rank={WIDTH}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    second_band()
    small_support()
