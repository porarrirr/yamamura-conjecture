"""Finite controls for upper-projective-triples.md, using only integer arithmetic."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod


def primes_to(n):
    sieve = bytearray([1]) * (n + 1)
    for k in range(2, isqrt(n) + 1):
        if sieve[k]:
            sieve[k * k :: k] = bytes((n - k * k) // k + 1)
    return [k for k in range(2, n + 1) if sieve[k]]


def cross(v, w):
    a, b, c = v
    d, e, f = w
    return b*f - c*e, c*d - a*f, a*e - b*d


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def rank_check(images, u, modulus):
    if len(images) == 1:
        return 1
    v, w = images[:2]
    normal = cross(v, w)
    g = gcd(*normal)
    assert g and g % modulus == 0
    if not any(dot(normal, z) for z in images):
        a = [x // g for x in normal]
        assert all(a)
        h = max(map(abs, a))
        k = next(i for i, x in enumerate(a) if abs(x) == h)
        for y, z in combinations(images, 2):
            det = abs(cross(y, z)[k])
            assert det and det % (modulus * h) == 0
        assert (len(images) - 1) * modulus * h <= 8 * u**2
        return 2
    delta = max(abs(dot(cross(x, y), z)) for x, y, z in combinations(images, 3))
    assert delta % modulus**2 == 0 and delta <= 48 * u**3
    assert len(images) * modulus**2 <= 27 * delta
    return 3


def multipliers(modulus, group, P, u, counts):
    rep = {p % modulus: p for p in P}
    f, m = len(group), len(P)
    assert len(rep) == m and all(v in group for v in rep)
    assert m*m <= 2 * f * (4*u**2 // modulus + 1)
    hits, extra = 0, 0
    images = defaultdict(list)
    for x in group:
        d = {p: rep[x*p % modulus] for p in P if x*p % modulus in rep}
        hits += len(d)
        if x == 1:
            continue
        r = len(d)
        extra += r * (r-1) * (r-2)
        for t in permutations(d, 3):
            images[t].append(tuple(d[p] for p in t))
    assert hits == m*m
    assert sum(map(len, images.values())) == extra
    if m*m >= 2 * (m + 2*f):
        assert m**6 <= 8 * f**2 * extra
        counts['large'] += 1
    counts['sets'] += 1
    counts['triples'] += m*(m-1)*(m-2)
    counts['extra'] += extra
    counts[1] += m*(m-1)*(m-2) - len(images)
    for t, others in images.items():
        counts[rank_check([t] + others, u, modulus)] += 1


def bands():
    counts = Counter()
    qs = primes_to(251)
    primes = primes_to(qs[-1]**2)
    for q in qs[1:]:
        Q = q*q
        for f in range(1, q):
            if (q-1) % f:
                continue
            # Lift each root a modulo q by expanding (a+q*t)^f modulo Q.
            group = set()
            for a in range(1, q):
                if pow(a, f, q) == 1:
                    t = -(pow(a, f, Q) // q) * pow(f * pow(a, f-1, q), -1, q) % q
                    group.add(a + q*t)
            assert len(group) == f and all(pow(x, f, Q) == 1 for x in group)
            for k in range((Q // f).bit_length()):
                u = 2**k
                P = [p for p in primes if u < p <= min(2*u, Q//f) and p > f and p in group]
                if u >= q:
                    assert len(P)**2 <= 10*u
                multipliers(Q, group, P, u, counts)
    return counts


def controls():
    counts = Counter()
    for q, u in [(7, 32), (11, 96), (13, 144), (17, 256)]:
        Q = q*q
        group = {x for x in range(1, Q) if x % q}
        P = [p for p in primes_to(2*u) if p > u]
        multipliers(Q, group, P, u, counts)
    return counts


def weighted(A, ell, T, counts):
    """Test the mixed energy inequality including loops and all labels."""
    def distribution(h):
        hist = Counter(a*t % ell for a in A for t in range(1, h+1))
        return [hist[r] + hist[-r % ell] for r in range(ell)]

    m = len(A)
    small, large = distribution(T), distribution(T*T)
    j = sum(x*x for x in small)
    big = sum(x*x for x in large)
    factors = Counter(a*b for a in range(1,T+1) for b in range(1,T+1))
    D = 4 * max(factors.values())**2
    degrees = [2 * sum(small[a*t % ell] for t in range(1,T+1)) for a in A]
    walks = sum(d*d for d in degrees)
    assert sum(degrees) == j
    assert j*j <= m * walks and walks <= D * big
    assert ell*big <= 2*ell*T*j + 64*m*m*(ell*T + T**4)
    counts['labels'] += j
    counts['weighted walks'] += walks
    counts['failures of unweighted bound'] += walks > big


def graph_check(P, ell, B, counts):
    A = [p for p in P if p != ell]
    m = len(A)
    assert len({p % ell for p in A}) == m and B*B < ell
    weighted(A, ell, B, counts)
    signed = [i for i in range(-B, B+1) if i]
    ratios = {a * pow(b, -1, ell) % ell: (a, b) for a, b in product(signed, repeat=2)}
    edges = {t: {w: ratios[w * pow(t, -1, ell) % ell] for w in A
                 if w != t and w * pow(t, -1, ell) % ell in ratios} for t in A}
    J = sum(map(len, edges.values()))
    walks = []
    for t in A:
        seen = set()
        directions = defaultdict(set)
        codes = Counter()
        for w, (a, b) in edges[t].items():
            assert t in edges[w]
            for z, (c, d) in edges[w].items():
                r, s = a*c, b*d
                assert (r*t-s*z) % ell == 0
                # Factor choices and t recover the intermediate residue and the endpoint.
                assert (r, s, a, b) not in seen
                seen.add((r, s, a, b))
                g = gcd(r, s) * (1 if s > 0 else -1)
                x, y = r//g, s//g
                chart = (x > 0, abs(x) <= y)
                h = max(abs(x), y)
                L = 1 << (h-1).bit_length()
                directions[z, chart, L].add((min(abs(x), y), h))
                codes[r, s] += 1
        for (_, _, L), points in directions.items():
            assert len(points) <= 1 + L**2 // ell
            for (x, y), (a, b) in combinations(points, 2):
                gap = abs(x*b - a*y)
                assert gap and gap % ell == 0
        for pair, number in codes.items():
            assert number <= 4 * prod(sum(x % i == 0 for i in range(1, abs(x)+1)) for x in pair)
        walks.append(len(seen))
    assert sum(walks) == sum(len(ns)**2 for ns in edges.values())
    assert J**2 <= m**2 * max(walks)
    counts['graphs'] += 1
    counts['edges'] += J
    counts['walks'] += sum(walks)


if __name__ == '__main__':
    print('subgroups', bands())
    print('full units', controls())
    checks = Counter()
    for u in (32, 64, 128, 256):
        P = [p for p in primes_to(2*u) if p > u]
        for ell in P:
            for B in (1, 2, 4, 8, 16):
                if B*B < ell:
                    graph_check(P, ell, B, checks)
    print('paths', checks)
