"""Integer controls for harmonic-orbit-jets.md, using only the standard library."""

from math import isqrt
from sys import version

Q = 71_305_346_262_837_903_920_837_165_057
F = 4_250_129_834_582_680_697_491
P = 837_413_666_117_111_792_611_851_029_995_513_057

# Lucas certificates: a generator and all distinct prime divisors of x-1.
CERTS = {
    Q: (3, [2, F]),
    F: (2, [2, 3, 5, 2542021, 55731638128123]),
    2542021: (2, [2, 3, 5, 13, 3259]),
    55731638128123: (2, [2, 3, 11, 1158324773]),
    1158324773: (2, [2, 11, 2393233]),
    2393233: (7, [2, 3, 73, 683]),
    P: (5, [2, 3, 105778741, 61342246457, 1344345014143553]),
    105778741: (2, [2, 3, 5, 59, 29881]),
    61342246457: (3, [2, 72797, 105331]),
    1344345014143553: (3, [2, 79, 265891023367]),
    265891023367: (3, [2, 3, 31, 4157, 11093]),
}


def prove_prime(x):
    assert x >= 2
    if x < 10**6:
        assert all(x % i for i in range(2, isqrt(x) + 1))
        return
    g, primes = CERTS[x]
    assert pow(g, x - 1, x) == 1
    left = x - 1
    for r in primes:
        assert 2 <= r < x and left % r == 0
        prove_prime(r)
        assert pow(g, (x - 1) // r, x) != 1
        while left % r == 0:
            left //= r
    assert left == 1


def check_gap():
    prove_prime(Q)
    prove_prime(P)
    assert Q - 1 == 2**24 * F
    assert pow(P, F, Q) == 1 and P % Q != 1  # F certified prime above
    assert Q**2 < F**3 and F**4 < Q**3
    n = Q**2
    assert 6 * 2**189 <= n < 7 * 2**189
    assert P <= n < P**2
    j = n // P
    m, u_bound = (Q + F - 1) // F, (j + F - 1) // F
    length = 896 * m**2 * u_bound
    assert 8 <= F < j < P and length <= j
    assert Q <= m * F and j <= u_bound * F
    # The two closest integer multiples minimize over all v, even outside
    # the smaller range required by actual_gap.
    gap, u, v = min(
        (abs(u * Q - v * j), u, v)
        for u in range(1, 16 * u_bound)
        for v in (u * Q // j, u * Q // j + 1)
    )
    assert gap >= length and v < 16 * m
    print(f"{n.bit_length()=}, {j=}, {m=}, {u_bound=}, {length=}")
    print(f"{gap=}, {u=}, {v=}")


def check_small():
    # Explicit expansion of the cleared polynomial in every small leading
    # band, including non-first powers of p. Check the differential identity.
    from math import lcm

    tests = higher = 0
    den = 1
    for n in range(1, 161):
        den = lcm(den, n)
        for p in range(2, n + 1):
            if any(p % r == 0 for r in range(2, isqrt(p) + 1)):
                continue
            t = p
            while t * p <= n:
                t *= p
            j = n // t
            assert den % p == 0 and (den // t) % p != 0
            expanded = [0] * (n + 1)
            deriv = [0] * (j + 1)
            for a in range(1, j + 1):
                inv = pow(a, -1, p)
                expanded[t * a] = (den // t) * pow(inv, t, p) % p
                deriv[a - 1] += a * inv
                deriv[a] -= a * inv
            assert expanded == [den % p] + [den // i % p for i in range(1, n + 1)]
            assert [a % p for a in deriv] == [1] + [0] * (j - 1) + [p - 1]
            higher += t > p
            tests += 1
    print(f"{tests=}, {higher=}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(version)
    check_small()
    check_gap()
