"""Exact controls for the four-base argument. Run with Python 3.12."""

from itertools import combinations, product
from math import gcd, lcm, prod


BASES = (3, 5, 7, 11)
DIM = len(BASES)
SLOPES = range(1, 9)
ROWS = {a: tuple(a**i for i in range(DIM)) for a in SLOPES}
GENERATORS = tuple(b * b for b in BASES)


def factors(n):
    q = 2
    while q * q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def order(x, r):
    assert x % r
    d = r - 1
    for q in factors(r - 1):
        while d % q == 0 and pow(x, d // q, r) == 1:
            d //= q
    return d


def direction_test(r):
    joint = lcm(*(order(x, r) for x in GENERATORS))
    indices = {}
    for a, row in ROWS.items():
        x = prod(pow(b, e, r) for b, e in zip(GENERATORS, row))
        d = order(x, r)
        assert joint % d == 0
        indices[a] = joint // d
    delta = 1
    for subset in combinations(SLOPES, DIM):
        det = prod(j - i for i, j in combinations(subset, 2))
        assert det % gcd(*(indices[a] for a in subset)) == 0
        delta = lcm(delta, det)
    assert joint ** (DIM - 1) * delta ** len(SLOPES) % prod(indices.values()) == 0
    # Only for the explicit height L=3. Distinct monomials have distinct
    # integer values, and a collision gives a signed relation modulo r.
    seen = {}
    for row in product(range(3), repeat=DIM):
        x = prod(b**e for b, e in zip(GENERATORS, row))
        if x % r in seen:
            z = tuple(e - f for e, f in zip(row, seen[x % r]))
            assert any(z) and all(-3 < v < 3 for v in z)
            pos = prod(b**max(v, 0) for b, v in zip(GENERATORS, z))
            neg = prod(b**max(-v, 0) for b, v in zip(GENERATORS, z))
            assert pos != neg and (pos - neg) % r == 0
            break
        seen[x % r] = row
    else:
        assert joint >= 3**DIM
    return joint < 3**DIM, sum(d == 1 for d in indices.values())


def line_test():
    # Compare direct exponents with the representation on the lines.
    side = 8
    box = set(product(range(1, side + 1), repeat=DIM))
    total = 0
    for v in ROWS.values():
        b = prod(g**a for g, a in zip(BASES, v))
        visited = set()
        for x in box:
            if all(t > a for t, a in zip(x, v)):
                continue
            m = prod(g**t for g, t in zip(BASES, x))
            y = x
            while y in box:
                assert y not in visited
                assert m == prod(g**t for g, t in zip(BASES, y))
                visited.add(y)
                y = tuple(t + a for t, a in zip(y, v))
                m *= b
        assert visited == box
        total += len(visited)
    return total


def main():
    pool = []
    for p in range(5, 2001, 2):
        if next(factors(p)) != p:
            continue
        r = max(factors(p - 1))
        k = (p - 1) // r
        if r > k and r > max(BASES) and pow(2, k, p) != 1:
            pool.append((p, r))
    checks = [direction_test(r) for r in sorted({r for _, r in pool})]
    print("p:", len(pool), "distinct r:", len(checks))
    print("determinants:", len(checks) * len(list(combinations(SLOPES, DIM))))
    print("joint < 81:", sum(x for x, _ in checks))
    print("full order directions:", sum(y for _, y in checks), "/", len(checks) * len(SLOPES))
    print("box points with multiplicity:", line_test())


if __name__ == "__main__":
    main()
