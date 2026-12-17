"""Two exact constant-one contact triangles and finite lifting controls.

Python 3.12, standard library. The power intervals use only integers.
"""
from itertools import product
from math import isqrt


def prefix(a, p, length=2):
    """Enclose 9**a in [lo, hi] * p**e by repeated squaring."""
    lo = hi = 1
    e = 0
    for digit in bin(a)[2:]:
        b = 9 if digit == "1" else 1
        lo, hi, e = b * lo * lo, b * hi * hi, e * 2
        while lo.bit_length() > 180:
            lo //= p
            hi = (hi + p - 1) // p
            e += 1
    # At the last step both endpoints can be rounded down.
    while lo >= p**length:
        lo //= p
        hi //= p
        e += 1
    assert lo == hi and p**(length - 1) <= lo < p**length
    return e + length - 1, lo


def roots(p, j, a):
    """Find every nontrivial 3-power root killed by f_j.

    Larger orders with residue degree s > 1 have minimal polynomial
    X**s - x with x of maximal 3-power order in F_p. All such cases
    meeting the degree bound are tested, even above the needed order.
    """
    assert all(p % i for i in range(2, isqrt(p) + 1))
    assert p % 3 == 1 and 1 <= j < p
    v = 1
    while (p - 1) % (3 * v) == 0:
        v *= 3
    assert v <= 9**min(a, 5)
    inv = [0] + [pow(i, -1, p) for i in range(1, j + 1)]
    found = []
    for x in range(2, p):
        if pow(x, v, p) != 1:
            continue
        d = v
        while pow(x, d // 3, p) == 1:
            d //= 3
        if sum(pow(x, i, p) * inv[i] for i in range(1, j + 1)) % p == 0:
            found.append((d, x))
        if d != v:
            continue
        s = 3
        while s <= j - 1:
            remainder = [0] * s
            for i in range(1, j + 1):
                remainder[i % s] += pow(x, i // s, p) * inv[i]
            assert any(c % p for c in remainder), (p, j, x, s)
            s *= 3
    return sorted(found)


def depth_digit(p, j, b, x):
    """p**e F_n at the lifted root, divided by p and reduced mod p."""
    P = p**2
    y = pow(x, p, P)
    assert pow(y, p, P) == y
    top = sum(pow(y, i, P) * pow(i, -1, P) for i in range(1, j + 1))
    assert top % p == 0
    second = sum(pow(x, i, p) * pow(i, -1, p)
                 for i in range(1, j * p + b + 1) if i % p)
    return (top // p + second) % p


def check_triangle(a, expected, detector):
    e2, head = prefix(a, 2, 3)
    assert head == 6 and e2 >= 4
    edges = []
    for p, record in zip((13, 19, 109, 271), expected, strict=True):
        e, head = prefix(a, p)
        j, b = divmod(head, p)
        assert e >= 2
        data = [(d, x, depth_digit(p, j, b, x)) for d, x in roots(p, j, a)]
        assert (j, b, data) == record and all(z for _, _, z in data)
        if p == 13:
            assert len(data) == 1
        else:
            (d, x, _), (f, y, _) = data
            edges.append((d, f, int(pow(x, d // 3, p) != pow(y, f // 3, p))))
    assert [(d, f) for d, f, _ in edges] == [(3, 9), (9, 27), (3, 27)]
    outcomes = []
    for bits in product(range(2), repeat=3):
        mask = dict(zip((3, 9, 27), bits, strict=True))
        outcomes.append([mask[d] ^ mask[f] ^ sign for d, f, sign in edges])
    for i in range(3):
        assert any(not any(r[:i] + r[i + 1:]) for r in outcomes)
    # These examples have separate second-band detectors.
    p = detector
    assert all(p % i for i in range(2, isqrt(p) + 1))
    assert prefix(a, p)[1] // p == 2
    assert pow(3 * (pow(2, pow(9, a, p - 1), p) + 1), (p - 1) // 2, p) == p - 1
    costs = sorted(map(sum, outcomes))
    print(a, edges, costs)
    return costs


def mul(x, y, n):
    """Carryless multiplication in F_2[t]/t**n, low bit first."""
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        y >>= 1
    return v % (1 << n)


def test_lift():
    # Binary rows 110 and 011. Arbitrary higher coefficients in *all*
    # six entries, including terms vanishing under augmentation.
    count = 0
    for n in (2, 4):
        for u in product(range(1 << (n - 1)), repeat=6):
            a, b, c, d, e, f = [2 * i + j for i, j in zip(u, (1, 1, 0, 0, 1, 1))]
            x = z = 1
            for k in range(1, n):
                x ^= (mul(a, x, n) ^ b ^ mul(c, z, n)) & (1 << k)
                z ^= (mul(d, x, n) ^ e ^ mul(f, z, n)) & (1 << k)
            assert x & z & 1
            assert mul(a, x, n) ^ b ^ mul(c, z, n) == 0
            assert mul(d, x, n) ^ e ^ mul(f, z, n) == 0
            count += 1
    print(count, "lifts")


if __name__ == "__main__":
    assert check_triangle(2551018, [
        (3, 7, [(3, 9, 3)]),
        (5, 13, [(3, 7, 10), (9, 17, 10)]),
        (14, 57, [(9, 105, 1), (27, 35, 71)]),
        (72, 17, [(3, 242, 242), (27, 156, 261)]),
    ], 43) == [0, 0, 2, 2, 2, 2, 2, 2]
    assert check_triangle(43914383, [
        (3, 10, [(3, 9, 5)]),
        (5, 0, [(3, 7, 18), (9, 17, 15)]),
        (74, 18, [(9, 38, 13), (27, 3, 22)]),
        (72, 172, [(3, 242, 133), (27, 156, 194)]),
    ], 7) == [1, 1, 1, 1, 1, 1, 3, 3]
    test_lift()
