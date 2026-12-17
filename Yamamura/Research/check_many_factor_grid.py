"""Exact finite controls for many-factor-grid.md, using the standard library."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

Q = (3, 5, 7, 11, 13, 17)
EDGES = tuple(product((0, 1), (2, 3), (4, 5)))
P = (1109473, 1112413, 1120549, 1136587, 1109291, 1101941, 1113971, 1135091)
FULL = (1 << len(P)) - 1
SPACE = prod(Q)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def sign(n, p):
    a = 3 * (pow(2, n, p) + 1)
    value = pow(a, (p - 1) // 2, p)
    assert value in (0, 1, p - 1)
    return -1 if value == p - 1 else value


def other_witness(n):
    for p in range(5, 100001, 2):
        if not prime(p):
            continue
        v, e = p, 1
        while v * p <= n:
            v *= p
            e += 1
        if 2 * v <= n < 3 * v and sign(n, p) == -1:
            return p, e
    raise AssertionError("no independent witness in the search")


def submasks(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            break
        s = (s - 1) & mask


def counts(hist):
    out = [0] * (FULL + 1)
    for mask, amount in hist.items():
        for s in submasks(mask):
            out[s] += amount
    return out


def edge_table(n, edge, p):
    """Encode the CRT variable as a single residue w modulo the product on this edge."""
    d = prod(Q[v] for v in edge)
    j, rem = divmod(p - 1, d)
    assert rem == 0 and gcd(j, SPACE) == 1 and prime(p)
    assert all(pow(2, (p - 1) // Q[v], p) != 1 for v in edge)
    table = []
    for w in range(d):
        x = n % j
        x += j * (((w - x) * pow(j, -1, d)) % d)
        assert 0 <= x < p - 1 and x % j == n % j and x % d == w
        table.append(sign(x, p))
    return d, table


def check(m, want_prime):
    assert m >= 1284239 and m % 2 == 1 and prime(m) == want_prime
    n = m * m
    assert n >> (n.bit_length() - 3) == 6
    assert all(2 * p**2 <= n < 3 * p**2 and sign(n, p) >= 0 for p in P)
    tables = [edge_table(n, e, p) for e, p in zip(EDGES, P, strict=True)]
    # A single w modulo SPACE runs over the entire six-variable product.
    hist = Counter()
    fibres = [[Counter() for _ in range(SPACE // d)] for d, _ in tables]
    allowed = []
    for w in range(SPACE):
        mask = sum(1 << i for i, (d, t) in enumerate(tables) if t[w % d] >= 0)
        hist[mask] += 1
        if mask == FULL:
            allowed.append(w)
        for (d, _), blocks in zip(tables, fibres, strict=True):
            blocks[w % (SPACE // d)][mask] += 1
    assert n % SPACE in allowed
    # Check every outside fibre and every subset of the neighbours.
    delta = Fraction()
    checked = 0
    for i, blocks in enumerate(fibres):
        adjacent = sum(1 << j for j in range(8) if j != i and set(EDGES[i]) & set(EDGES[j]))
        assert adjacent.bit_count() == 6
        size = tables[i][0]
        for block in blocks:
            c = counts(block)
            assert c[0] == size
            excess = max(2 * c[s | (1 << i)] - c[s] for s in submasks(adjacent))
            delta = max(delta, Fraction(excess, 2 * size))
            checked += 1 << adjacent.bit_count()
    b = Fraction(7, 8)
    assert delta <= (b - Fraction(1, 2)) * b**6
    masses = counts(hist)
    assert all(masses[s] <= SPACE * b**s.bit_count() for s in range(FULL + 1))
    assert SPACE * b**8 < prod(q - 1 for q in Q)
    # Replay every surviving label, including the actual degree.
    positions = Counter()
    actual = None
    for w in allowed:
        prefix = allowed
        for i, q in enumerate(Q):
            histogram = Counter(v % q for v in prefix)
            heavy = {r for r, c in histogram.items() if len(prefix) < (q - 1) * c}
            assert len(heavy) <= q - 1
            if w % q in heavy:
                positions[i] += 1
                if w == n % SPACE:
                    actual = (q, n % q, len(heavy))
                break
            prefix = [v for v in prefix if v % q == w % q]
        else:
            raise AssertionError("missed a surviving label")
    assert actual and sum(positions.values()) == len(allowed)
    print(f"m={m} fibres*subsets={checked} max_error={delta} joint={len(allowed)} "
          f"first_hit={[positions[i] for i in range(6)]} actual={actual} "
          f"other_witness={other_witness(n)}")


if __name__ == "__main__":
    check(1816503, False)
    check(1816523, True)
