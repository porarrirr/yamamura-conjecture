"""Integer controls for harmonic-orbit-jets.md, using only the standard library."""

from math import isqrt
from sys import version

Q = 71_305_346_262_837_903_920_837_165_057
F = 4_250_129_834_582_680_697_491
P = 837_413_666_117_111_792_611_851_029_995_513_057

# Lucas certificates: a generator and all distinct prime divisors of x-1.
CERTS = {
    15600926743123649: (3, [2, 243764480361307]),
    243764480361307: (2, [2, 3, 199, 1069, 190980221]),
    190980221: (2, [2, 5, 2131, 4481]),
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
    assert F**4 >= 2**16 * Q**2 * j  # also excluded by (8)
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


def check_rank():
    """Directly row-reduce the polynomials of §5.1 in the monomial basis."""
    from itertools import product

    tests = 0
    for p in (37, 67, 101):
        prove_prime(p)
        for j in (p // 2, p - 2, p - 1):
            powers = [[1], [0] + [pow(i, -1, p) for i in range(1, j + 1)]]
            square = [0] * (2 * j + 1)
            for i, a in enumerate(powers[1]):
                for k, b in enumerate(powers[1]):
                    square[i + k] = (square[i + k] + a * b) % p
            powers.append(square)
            for a, length, e in product(range(2, 5), (2, 3), (2, 3)):
                t = length * e
                if t * (a - 1) + t * (t - 1) // 2 >= j - a:
                    continue
                # Every gap is too short for the original AL-spacing lemma.
                for gaps in product(range(a, a * length), repeat=e - 1):
                    shifts = [0]
                    for gap in gaps:
                        shifts.append(shifts[-1] + gap)
                    size = shifts[-1] + a + (length - 1) * j
                    basis = {}
                    for s, i, k in product(shifts, range(a), range(length)):
                        row = [0] * size
                        row[s + i:s + i + len(powers[k])] = powers[k]
                        for pivot in range(size):
                            b = row[pivot]
                            if not b:
                                continue
                            if pivot not in basis:
                                inv = pow(b, -1, p)
                                basis[pivot] = [v * inv % p for v in row]
                                break
                            row = [(v - b * w) % p for v, w in zip(row, basis[pivot])]
                    assert len(basis) == e * a * length
                    tests += 1
    print(f"independent families: {tests}")


def check_cover():
    """Count actual residues and kept shifts, including coincident shifts."""
    from itertools import product

    tests = crowded = 0
    for d, j, a, b, e, depth in product(
        range(1, 25), range(1, 25), range(1, 5), range(1, 5), range(1, 5), (1, 3)
    ):
        shifts = sorted({i * j + u * d for i in range(b) for u in range(e)})
        kept = []
        for s in shifts:
            if not kept or s >= kept[-1] + a:
                kept.append(s)
        residues = {(i + v * j) % d for i in range(a + depth) for v in range(2 * b)}
        assert e * len(residues) <= 2 * len(kept) * (2 * a + depth)
        crowded += len(kept) < b * e
        tests += 1
    print(f"support covers: {tests}, {crowded=}")


def check_layers():
    q = 15_600_926_743_123_649
    prove_prime(q)
    r = (q - 1) // 64
    assert q - 1 == 64 * r and r in CERTS[q][1]
    assert r**4 >= 2**16 * q**3
    assert r**5 <= 324 * q**4 * q.bit_length()**6  # #985 (7) does not apply
    n = q**2
    assert 6 * 2**105 <= n < 7 * 2**105
    assert q % 3 == 2 and 2 * 3**67 <= n < 3**68
    # This is a test of the new criterion, not a residual root.
    prove_prime(191)
    assert 2 * 191**14 <= n < 3 * 191**14
    assert pow(3 * (pow(2, n, 191) + 1), 95, 191) == 190
    print(f"two-layer test: {q=}, {r=}, {n=}, band witness 191^14")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(version)
    check_small()
    check_gap()
    check_rank()
    check_cover()
    check_layers()
