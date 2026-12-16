"""Exact controls for research/strategies/power-layer-rank.md. Python 3."""

from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def raw_bit(p, exponent):
    value = pow(1 - pow(-2, exponent, p), (p - 1) // 2, p)
    assert value in (1, p - 1)
    return int(value == p - 1)


def control_cube():
    # q ranges over all units, not just primes, in this residue-model test.
    p, big_l, big_d = 28211, 5 * 7 * 13, 31
    m = big_l * big_d
    assert prime(p) and p == 2 * m + 1 and pow(-2, m, p) == 1
    assert all(pow(-2, m // r, p) != 1 for r in (5, 7, 13, 31))
    # CRT changes of order 2,3,4 supported on one coordinate each.
    shifts = []
    for j, ell in enumerate((5, 7, 13), start=2):
        t = next(v for v in range(1, m, m // ell)
                 if pow(v, j, m) == 1 and all(pow(v, i, m) != 1 for i in range(1, j)))
        shifts.append(t)
    cube = [prod(t for i, t in enumerate(shifts) if mask >> i & 1) % m
            for mask in range(8)]
    assert len(set(v % big_l for v in cube)) == len(cube)
    assert all(v % big_d == 1 for v in cube)
    units = [v for v in range(1, m) if gcd(v, m) == 1]
    # The raw signs use C=9, exponents j=1,...,4 and every b|C.
    bit = {v: raw_bit(p, v) for v in units}
    rows = {v: [sum(bit[b * v**j % m] for b in (1, 3, 9)) % 2
                for j in range(1, 5)] for v in units}
    negative = 0
    for v in units:
        shifted = [rows[t * v % m] for t in cube]
        sums = [sum(col) % 2 for col in zip(*shifted)]
        assert sums[1:] == [0, 0, 0]
        negative += sums[0]
    assert 0 < negative < len(units)
    print("cube units, negative cube products", len(units), negative)


def layer_row(p, q):
    # Möbius inversion on the (3,q) exponent rectangle.
    bits = {(i, j): raw_bit(p, 3**i * q**j) for j in range(5) for i in range(3)}
    return sum((bits[i, j] ^ bits.get((i-1, j), 0) ^ bits.get((i, j-1), 0)
                ^ bits.get((i-1, j-1), 0)) << (3*j + i - 1)
               for i, j in bits if i + j)


def control_rank():
    q = 9_230_485_463
    k = 135
    lower, upper = 3 * 2**(k - 1), 7 * 2**(k - 2)
    n = 9 * q**4
    assert prime(q) and lower < n < upper
    tests = [30931, 30971, 31019, 31051, 31091, 31123, 31139,
             31147, 31219, 31259, 31267, 31307, 31379, 31387]
    assert len(set(tests)) == 14
    rows = []
    for p in tests:
        assert prime(p) and p % 8 == 3 and 2*p**9 < lower < upper < 3*p**9
        v = layer_row(p, q)
        # Full conductor product telescopes to the auxiliary full character.
        assert v.bit_count() % 2 == raw_bit(p, n) ^ raw_bit(p, 1)
        rows.append(v)
    hits = [sum((v & sub).bit_count() % 2 for v in rows)
            for sub in range(1, 1 << 14)]
    assert min(hits) >= 1
    print("degree, detected subproducts, full-product hits", n, len(hits), hits[-1])


if __name__ == "__main__":
    control_cube()
    control_rank()
