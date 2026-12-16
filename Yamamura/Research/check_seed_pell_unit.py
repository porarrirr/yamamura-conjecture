"""Replay the positive Pell generator independently by continued fractions."""

from math import isqrt, prod
import platform


def pell_generators(radicand):
    """Return the first positive solution of norm +1 and first of norm -1, if any."""
    initial = isqrt(radicand)
    assert initial * initial < radicand
    offset, denominator, digit = 0, 1, initial
    old_x, x, old_y, y = 0, 1, 1, 0
    negative = None
    while True:
        old_x, x = x, digit * x + old_x
        old_y, y = y, digit * y + old_y
        norm = x * x - radicand * y * y
        if norm == 1:
            return (x, y), negative
        if norm == -1 and negative is None:
            negative = (x, y)
        offset = denominator * digit - offset
        denominator = (radicand - offset * offset) // denominator
        digit = (initial + offset) // denominator


def is_prime(p):
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    return all(p % divisor for divisor in range(3, isqrt(p) + 1, 2))


# Complete factorizations of C_n. Each primality claim is checked by division.
KERNEL_CONTROLS = {
    1: {},
    3: {3: 1},
    5: {11: 1},
    9: {3: 2, 19: 1},
    15: {3: 1, 11: 1, 331: 1},
    21: {3: 1, 43: 1, 5419: 1},
    25: {11: 1, 251: 1, 4051: 1},
    27: {3: 3, 19: 1, 87211: 1},
    45: {3: 2, 11: 1, 19: 1, 331: 1, 18837001: 1},
    49: {43: 1, 4363953127297: 1},
    81: {3: 4, 19: 1, 163: 1, 87211: 1, 135433: 1, 272010961: 1},
}


def check_pell_order(n, d, y):
    assert 3 * d * y * y == 2**n + 1
    expected = (2 ** (n + 1) + 1, 2 ** ((n + 1) // 2) * y)
    generator, negative = pell_generators(6 * d)
    assert generator == expected and negative is None


def main():
    orders = 0
    for n in range(1, 128, 2):
        c = (2**n + 1) // 3
        y = 1
        while c % (y * y) == 0:
            check_pell_order(n, c // (y * y), y)
            orders += 1
            y *= 3

    kernels = set()
    for n, factors in KERNEL_CONTROLS.items():
        assert all(is_prime(p) for p in factors)
        assert prod(p**e for p, e in factors.items()) == (2**n + 1) // 3
        d = prod(p for p, e in factors.items() if e % 2)
        y = prod(p ** (e // 2) for p, e in factors.items())
        assert d not in kernels
        kernels.add(d)
        assert (d == 1) == (n == 1)
        check_pell_order(n, d, y)
        index = 3 if d % 3 == 0 else 1
        generator, negative = pell_generators(6 * d // (index * index))
        if n == 3:
            assert generator == (3, 2) and negative == (1, 1)
        else:
            assert generator == (2 ** (n + 1) + 1, index * 2 ** ((n + 1) // 2) * y)
            assert negative is None

    # The positive unit theorem holds at n=25, but every Band-2 power is
    # singular for the unreduced seed 3(2^n+1). This degree precedes the residual set.
    n = 25
    band = []
    for p in filter(is_prime, range(2, n // 2 + 1)):
        power = p
        while 2 * power <= n:
            if 3 * power > n:
                band.append((p, power))
            power *= p
    assert band == [(3, 9), (11, 11)]
    assert all(3 * (2**n + 1) % p == 0 for p, _ in band)
    print(f"Python {platform.python_version()}: 64 odd exponents, {orders} Pell orders, "
          f"{len(kernels)} fully factored maximal orders, n=3 and n=25 controls passed.")


if __name__ == "__main__":
    main()
