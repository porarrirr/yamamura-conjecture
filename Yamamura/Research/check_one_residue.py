"""Exact finite checks of the one-residue tables. Python standard library."""

from math import gcd, isqrt, lcm, prod


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def order_certificate(n, base):
    """Exhibit order n-1, using complete trial factorization of n-1."""
    k = n - 1
    factors = []
    d = 2
    while d * d <= k:
        if k % d == 0:
            factors.append(d)
            while k % d == 0:
                k //= d
        d += 1
    if k > 1:
        factors.append(k)
    assert pow(base, n - 1, n) == 1
    assert all(pow(base, (n - 1) // q, n) != 1 for q in factors)


def sign(a, p):
    x = pow(a, p // 2, p)
    assert x in (1, p - 1)
    return 1 if x == 1 else -1


def table(p, b):
    assert prime(p)
    divisor = b if b % 2 else 2 * b
    d, rem = divmod(p - 1, divisor)
    assert not rem and d % b == 1
    z = pow(2, d, p)
    assert pow(z, b, p) == 1
    assert all(pow(z, j, p) != 1 for j in range(1, b))
    values = [sign(3 * (1 + 2 * pow(z, j, p)), p) for j in range(b)]
    # Check the full CRT transport independently on a complete period.
    for j in range(b):
        n = 1 + d * j
        assert sign(3 * (1 + pow(2, n, p)), p) == values[(n - 1) % b]
    return d, values


def controls():
    for b, p in [(3, 13), (5, 39581), (7, 136277), (9, 1322173), (16, 10070561)]:
        d, values = table(p, b)
        assert values == [1] + [-1] * (b - 1)
        print(f"b={b:2}  p={p:8}  d={d:6}  order={b}  negative entries={b-1}")


def common_band():
    rows = [(1322173, 5), (6571, 8), (118189, 6)]
    tables = [table(p, 9) for p, _ in rows]
    step = lcm(*(d for d, _ in tables))
    assert step == 176039121860 and gcd(step, 9) == 1
    lower = max(2 * p**e for p, e in rows)
    upper = min(3 * p**e for p, e in rows)
    first = (isqrt(lower - 1) + step - 1) // step
    last = (isqrt(upper - 1) - 1) // step
    counts = {0: 0, 1: 0, 4: 0, 7: 0}
    signs = {}
    for k in range(first, last + 1):
        m = 1 + k * step
        n = m * m
        assert lower <= n < upper and (n >> (n.bit_length() - 3)) == 6
        col = []
        for (p, e), (d, values) in zip(rows, tables, strict=True):
            assert 2 * p**e <= n < 3 * p**e and (n - 1) % d == 0
            a = sign(3 * (1 + pow(2, n, p)), p)
            assert a == values[(n - 1) % 9]
            col.append(a)
        assert signs.setdefault(n % 9, col) == col
        counts[n % 9] += 1
    assert signs == {0: [-1, 1, -1], 1: [1, 1, 1], 4: [-1, -1, 1], 7: [-1, 1, 1]}
    assert sum(counts.values()) == 95
    for mask in range(1, 8):
        active = [a for i, a in enumerate((0, 4, 7)) if (mask >> i) & 1]
        assert any(prod(signs[a][j] for a in active) == -1 for j in range(3))
    print(f"common progression k={first}..{last}, counts by degree mod 9: {counts}")
    for a, k, base in [(0, 16150, None), (4, 16158, 37), (7, 16169, 3), (1, 16182, 13)]:
        assert first <= k <= last
        m = 1 + k * step
        assert m * m % 9 == a
        if base is None:
            assert m % 3 == 0 and m > 3
        else:
            order_certificate(m, base)
        print(f"m={m}  {'prime' if base else 'composite'}  n mod 9={a}  {signs[a]}")


def rank(rows):
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def mixed_modulus():
    """Use all the nontrivial divisors of 45 in a single common band."""
    # (p, b, e), all chosen with d = (p-1)/b coprime to 45.
    rows = [
        (67, 3, 1651), (9967, 3, 754), (6131, 5, 796),
        (8231, 5, 770), (35831, 5, 662), (348431, 5, 544),
        (75583, 9, 618), (373987, 9, 541), (453367, 9, 533),
        (815599, 9, 510), (815923, 9, 510), (883963, 9, 507),
        (154591, 15, 581), (190591, 15, 571), (303091, 15, 550),
        (310291, 15, 549), (644191, 15, 519), (1267891, 15, 494),
        (1381291, 15, 491), (1644991, 15, 485), (2091871, 45, 477),
        (3825271, 45, 458), (3954871, 45, 457), (6862771, 45, 441),
        (8531371, 45, 435), (8847271, 45, 434), (12411271, 45, 425),
        (15691771, 45, 419), (17676271, 45, 416), (20794771, 45, 412),
        (22568671, 45, 410), (23524471, 45, 409), (26651071, 45, 406),
        (26675371, 45, 406), (30271771, 45, 403), (30279871, 45, 403),
        (34459471, 45, 400), (35974171, 45, 399), (35990371, 45, 399),
        (39270871, 45, 397), (39295171, 45, 397), (41069071, 45, 396),
        (46949671, 45, 393), (74441071, 45, 383),
    ]
    X = 319 << 5000
    top = 101 * X // 100
    assert (X * X).bit_length() == (top * top).bit_length()
    assert all(y * y >> ((y * y).bit_length() - 3) == 6 for y in (X, top))
    step = lcm(*((p - 1) // b for p, b, _ in rows))
    assert step.bit_length() == 603 and gcd(step, 45) == 1 and step % 2 == 0
    # Choose actual odd degrees 1 + r mod 45 and actual roots m for all
    # nonidentity square residues. Impose 1 mod step on each by CRT.
    def choose(lower, residue):
        k = (lower - 1 + step - 1) // step
        k += ((residue - 1) * pow(step, -1, 45) - k) % 45
        return 1 + step * k

    degrees = [choose(X * X, r + 1) for r in range(1, 45)]
    assert all(X * X <= n <= top * top and n % 45 == (r + 1) % 45
               for r, n in enumerate(degrees, 1))
    roots = {(m * m - 1) % 45: m for i in range(45)
             if ((m := choose(X, i)) ** 2 - 1) % 45}
    assert len(roots) == 11 and all(X <= m <= top for m in roots.values())
    full, squares, sizes = [], [], []
    for p, b, e in rows:
        assert 45 % b == 0 and p % 4 == 3
        assert 2 * p**e <= X * X and top * top < 3 * p**e
        d, values = table(p, b)
        assert step % d == 0

        def actual(n):
            a = sign(3 * (1 + pow(2, n, p)), p)
            assert a == values[(n - 1) % b]
            return int(a == -1)

        full.append(sum(actual(n) << i for i, n in enumerate(degrees)))
        squares.append(sum(actual(m * m) << i for i, m in enumerate(roots.values())))
        if len(full) in (2, 6, 12, 20, 44):
            sizes.append(rank(full))
    assert sizes == [2, 6, 12, 20, 44] and rank(squares) == 11
    print(f"mod 45, ranks after each divisor: {sizes}, actual square degrees: {rank(squares)}")


if __name__ == "__main__":
    controls()
    common_band()
    mixed_modulus()
