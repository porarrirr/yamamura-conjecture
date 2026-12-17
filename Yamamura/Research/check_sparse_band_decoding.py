"""Small exact controls for Sections 5 and 6 of sparse-band-decoding.md."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from sympy import Matrix, Poly, isprime, primerange, symbols
from sympy.ntheory.modular import crt


def sign(n, p):
    residue = pow(3 * (pow(2, n, p) + 1), (p - 1) // 2, p)
    assert residue in (0, 1, p - 1)
    return -1 if residue == p - 1 else residue


def good_edge(p, coordinates):
    return (isprime(p) and
            all(pow(2, (p - 1) // r, p) != 1 for r in coordinates))


def check_prefixes(passing, moduli):
    """Test (9) with a gain of 11/10. Store i=(n-1)/2 at each depth."""
    n = len(passing)
    assert sum(passing)*11**len(moduli) < n*10**len(moduli)
    levels = [passing]
    for q in reversed(moduli):
        row = levels[-1]
        width = len(row)//q
        levels.append([sum(row[i::width]) for i in range(width)])
    levels.reverse()
    hist = Counter()
    for i, allowed in enumerate(passing):
        if not allowed:
            continue
        for j, q in enumerate(moduli):
            parent, child = levels[j], levels[j+1]
            if 10*q*child[i % len(child)] >= 11*parent[i % len(parent)]:
                hist[j] += 1
                break
        else:
            raise AssertionError(i)
    assert sum(hist.values()) == sum(passing)
    return [hist[j] for j in range(len(moduli))]


def three_edges():
    """Exhaust all odd labels and all frozen complements in an actual band."""
    edges = ((3, 5, 79), (19, 7, 11), (3, 7, 79))
    axes = (3, 19), (5, 7), (79, 11)
    moduli = tuple(q for axis in axes for q in axis)
    assert all(isprime(q) for q in moduli)
    size = prod(moduli)
    periods = [prod(row) for row in edges]
    primes = [2 * v + 1 for v in periods]
    assert all(good_edge(p, e) for p, e in zip(primes, edges))
    lo, hi = 2 * max(primes), 3 * min(primes)
    assert lo <= 83**2 < hi
    tables = [[sign(2 * i + 1, p) for i in range(v)]
              for v, p in zip(periods, primes)]
    # Index i represents degree 2i+1. For edge j, i mod (size/periods[j])
    # fixes exactly the complementary coordinates.
    fibers = [[Counter() for _ in range(size // v)] for v in periods]
    counts = Counter()
    passing = bytearray(size)
    for i in range(size):
        scores = tuple(a[i % v] for a, v in zip(tables, periods))
        counts[scores] += 1
        passing[i] = sum(scores) >= 1
        for row in fibers:
            row[i % len(row)][scores] += 1
    assert sum(counts.values()) == size
    # t=log(13/12), so 1/13 <= t <= 1/12. Test every neighbour subset
    # and either sign of every factor, including the distinguished edge.
    base = Fraction(13, 12)
    worst, tests = Fraction(), 0
    for j, (v, rows) in enumerate(zip(periods, fibers)):
        neighbors = [a for a in range(3) if a != j and
                     set(edges[j]).intersection(edges[a])]
        assert len(neighbors) <= 2
        for factors in product((-1, 0, 1), repeat=len(neighbors)):
            weights = {s: s[j] * base**sum(f*s[a]-1
                       for a, f in zip(neighbors, factors) if f)
                       for s in counts}
            for row in rows:
                assert sum(row.values()) == v
                value = abs(sum(weights[s]*c for s, c in row.items())) / v
                worst = max(worst, value)
                tests += 2
    assert worst <= 1 / (13 * base**4)
    lengths = []
    for pattern in product((-1, 1), repeat=3):
        # 0 < 12t <= 1, so threshold 4t|E| is equivalent to score >= 1.
        length = sum(c for s, c in counts.items()
                     if sum(x*y for x, y in zip(pattern, s)) >= 1)
        assert length <= size * (1 - Fraction(6, 12**2))
        lengths.append(length)
    assert sum(passing) == lengths[-1]
    print("prefix witnesses", check_prefixes(passing, moduli))
    chosen = tuple(sign(83**2, p) for p in primes)
    assert chosen == (-1, 1, 1)
    print("three edges", primes, "degrees", (lo, hi), "labels", size,
          "local tests", tests, "max", worst, "lengths", lengths)


def interpolate(primes, lists, upper, need, degree):
    """Integer span from Section 6. Require an exact size certificate."""
    b = max(map(len, lists))
    modulus = prod(primes)
    x = symbols("x")
    parts = [Poly(x**(b-len(row)) * prod(x-a for a in row), x) for row in lists]
    coefs = [int(crt(primes, [int(p.nth(j)) for p in parts])[0]) for j in range(b)]
    g = x**b + sum(a*x**j for j, a in enumerate(coefs))
    basis = [modulus*x**i for i in range(b)] + [g*x**i for i in range(degree-b+1)]
    mat = Matrix([[int(row.nth(i))*upper**i for i in range(degree+1)]
                  for row in (Poly(poly, x) for poly in basis)])
    assert abs(mat.det()) == modulus**b * upper**(degree*(degree+1)//2)
    reduced, change = mat.lll_transform()
    assert reduced == change * mat
    vector = list(reduced.row(0))
    assert all(a % upper**i == 0 for i, a in enumerate(vector))
    poly = Poly(sum((a // upper**i)*x**i for i, a in enumerate(vector)), x)
    assert not poly.is_zero
    assert all(poly.eval(a) % q == 0 for q, row in zip(primes, lists) for a in row)
    bound = sum(abs(int(a)) for a in vector)
    assert bound < prod(sorted(primes)[:need])
    roots = [int(r) for r in poly.ground_roots() if r.is_integer and 0 <= r <= upper
             and sum(int(r) % q in row for q, row in zip(primes, lists)) >= need]
    return roots, bound, int(poly.degree())


def bank():
    """Choose primes from the common band independently of prescribed signs."""
    xs = list(primerange(23003, 25000))
    ys = list(primerange(58001, 175000))
    groups = {}
    for q in primerange(101, 211):
        rows = []
        for r, s in product(xs, ys):
            p = 2*r*s*q + 1
            if 2*p > 1284247**2 or 3*p <= 1284263**2:
                continue
            if good_edge(p, (r, s, q)):
                rows.append((r, s, p))
                if len(rows) == 40:
                    break
        assert len(rows) == 40
        groups[q] = rows
    return groups


def noisy_prefix(data, m):
    """A fixed, supplied prefix. Only the last prime varies across trials."""
    n = m*m
    assert 6 * 2**38 <= n < 7 * 2**38
    primes = sorted(data)
    lists = []
    negatives = zeros = 0
    for j, q in enumerate(primes):
        # Keep n modulo 2 and all the other coordinates fixed. The chosen
        # template has four flips per list. Five lists encode an incorrect
        # residue at the last position, with all earlier positions fixed.
        bad = int(j % 5 == 0)
        score = [0] * q
        for i, (r, s, p) in enumerate(data[q]):
            raw = sign(n, p)
            negatives += raw < 0
            zeros += raw == 0
            step = 2*r*s
            inv = pow(step, -1, q)
            template = sign(n + step * (bad*inv % q), p)
            target = (template or 1) * (-1 if i < 4 else 1)
            for a in range(q):
                exponent = n + step * (((a - n)*inv) % q)
                assert exponent % q == a and (exponent - n) % step == 0
                score[a] += target * sign(exponent, p)
        row = [a for a in range(q) if score[a] >= 30]
        lists.append(row)
    hits = sum(n % q in row for q, row in zip(primes, lists))
    assert negatives and hits == 16
    assert all(row == [(n + int(j % 5 == 0)) % q]
               for j, (q, row) in enumerate(zip(primes, lists)))
    roots, bound, degree = interpolate(primes, lists, 2*10**12, 16, 1)
    assert roots == [n]
    print("prefix", m, "primes", len(primes), "hits", hits, "list sizes",
          sorted(Counter(map(len, lists)).items()), "negative", negatives,
          "zero", zeros, "degree", degree, "bound", bound, "roots", roots)


if __name__ == "__main__":
    three_edges()
    assert isprime(1284263) and 1284247 == 347*3701 and isprime(347) and isprime(3701)
    data = bank()
    assert len({p for rows in data.values() for _, _, p in rows}) == 40*len(data)
    for root in (1284263, 1284247):
        noisy_prefix(data, root)
