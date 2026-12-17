"""Exact checks for large-integer-shifts.md. Python 3.12, stdlib only."""

from itertools import product
from math import isqrt, lcm

# n = r^2 s^2. The actual labels correspond to r = 2 and s = -6
# modulo the chosen odd periods. Bits are in lexicographic (i,j) order.
POWERS = list(product(range(3), repeat=2))[1:]
LABELS = [2**i * 6**j for i, j in POWERS]
PRIMES = [46703, 46727, 49919, 53279, 57047, 61007, 65327, 75239]
BITS = 640
A = 1 << BITS
SCALE = A**4


def factors(n):
    """Trial division with multiplicity, used only for small inputs."""
    d = 2
    while d * d <= n:
        while n % d == 0:
            yield d
            n //= d
        d += 1
    if n > 1:
        yield n


def proth(lower, modulus, residue):
    """Find a provable prime in the class, using a fixed witness 7."""
    step = 1 << 321
    k = (residue - 1) * pow(step, -1, modulus) % modulus
    if k % 2 == 0:
        k += modulus
    # First admissible k at or above the lower bound.
    stride = 2 * modulus * step
    k += 2 * modulus * ((lower - 1 - k * step + stride - 1) // stride)
    for _ in range(10000):
        n = k * step + 1
        assert n >= lower and n % modulus == residue % modulus
        assert 0 < k < step and k % 2 == 1
        if pow(7, (n - 1) // 2, n) == n - 1:
            # Every prime divisor l has 2^321 | l-1 by the order of 7.
            # Thus every l exceeds sqrt(n).
            assert step * step > n
            return n
        k += 2 * modulus
    raise AssertionError("prime not found")


def sign_bit(p, x):
    e = pow(x, (p - 1) // 2, p)
    assert e in (1, p - 1)
    return int(e == p - 1)


def row(p, lengths):
    return sum(sign_bit(p, (pow(2, t, p) + 1) * pow(3, -1, p)) << i
               for i, t in enumerate(lengths))


def check_primitive():
    count = 0
    for a in range(1, 9):
        for b in range(8):
            t = 2**a * 3**b
            if t > 90:
                continue
            # Check *exactly* the order and odd multiplicity in 2^t+1.
            y = 2 ** (t // 3 if b else t)
            c = y * y - y + 1 if b else y + 1
            assert isqrt(c) ** 2 != c
            # No need to factor an exponential-size integer. Search for a
            # prime witness below a fixed limit in the required progression.
            for r in range(2*t+1, 2000000, 2*t):
                if c % r or next(factors(r)) != r:
                    continue
                z, v = 2**t+1, 0
                while z % r == 0:
                    z //= r
                    v += 1
                if v % 2 == 1:
                    assert r >= 5 and pow(2, 2*t, r) == 1
                    assert all(pow(2, j, r) != 1 for j in range(1, 2*t))
                    count += 1
                    break
            else:
                raise AssertionError(t)
    return count


def main():
    print("primitive labels checked", check_primitive())
    periods = [(p-1)//2 for p in PRIMES]
    modulus = lcm(*periods)
    r = proth(A, modulus, 2)
    s = proth(isqrt(8*A*A//5)+1, modulus, -6)
    assert r != s
    n = (r*s)**2
    assert n.bit_length() == 2561 and 6*SCALE < 4*n < 7*SCALE
    assert 8*SCALE <= 5*n and 50*n <= 88*SCALE
    lengths = [r**i * s**j for i, j in POWERS]
    rows = []
    exps = []
    for p, v in zip(PRIMES, periods):
        assert list(factors(p)) == [p] and p % 24 == 23
        f = list(factors(v))
        assert len(f) == len(set(f)) and min(f) >= 11
        assert pow(2, v, p) == 1 and sign_bit(p, 3) == 0
        u, e = p, 1
        while 10*p*u <= 8*SCALE:
            u, e = p*u, e+1
        assert 10*u <= 8*SCALE and 88*SCALE < 150*u
        assert 2*u <= n < 3*u
        exps.append(e)
        actual = row(p, lengths)
        assert actual == row(p, LABELS)
        # Invert cumulative products on the divisor lattice to recover
        # the bits of the eight individual cyclotomic resultants.
        single = 0
        for i, d in enumerate(lengths):
            bit = (actual >> i) & 1
            for j in range(i):
                if d % lengths[j] == 0:
                    bit ^= (single >> j) & 1
            single |= bit << i
        assert (single.bit_count() & 1) == sign_bit(p, 3*(1+pow(2, n, p)))
        rows.append(single)
    hits = [sum((mask & x).bit_count() & 1 for x in rows)
            for mask in range(1, 256)]
    assert min(hits) > 0 and max(hits) == 8
    print("degree bits", n.bit_length(), "modulus bits", modulus.bit_length())
    print("band exponents", exps)
    print("conductor rows", rows)
    print("detected products", len(hits), "full product hits", hits[-1])


if __name__ == "__main__":
    main()
