"""Exact controls for #871. Run with CPython and python-flint 0.9.0, without -O."""

from itertools import combinations
from math import gcd, isqrt, lcm, prod

from flint import fmpz_poly as ZP, nmod_poly as FP


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def bit(x, p):
    assert prime(p) and p > 2 and x % p
    e = pow(x, (p - 1) // 2, p)
    assert e in (1, p - 1)
    return int(e != 1)


def bits(x, p):
    return sum(bit(v, p) << i for i, v in enumerate(x))


def rank(columns):
    pivots = {}
    for v in columns:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def prefix(n, p):
    k, b = 0, n
    while b >= p:
        k, b = k + 1, b // p
    assert b * p**k <= n < (b + 1) * p**k
    return k, b


def strict_q3(n):
    M = 1 << (n.bit_length() - 1)
    assert 6 * M < 4 * n < 7 * M


def harmonic(p, b):
    assert prime(p) and 2 <= b < p
    return FP([b * pow(i, -1, p) for i in range(1, b + 1)], p)


def geom(n, h, p):
    """X^n and 1+...+X^(n-1) modulo h. No cancellation of X-1."""
    x = FP([0, 1], p)
    a, u = FP([1], p), FP([], p)
    for digit in bin(n)[2:]:
        u, a = u * (1 + a) % h, a * a % h
        if digit == "1":
            u, a = (u + a) % h, a * x % h
    assert ((x - 1) * u - a + 1) % h == 0
    return a, u


def projected(n, p, ds):
    k, b = prefix(n, p)
    assert k >= 1 and all(d > 1 and n % d == 0 for d in ds)
    h = harmonic(p, b)
    g = geom(n, h, p)[1]
    raw = []
    for d in ds:
        phi = FP(list(map(int, ZP.cyclotomic(d))), p)
        raw.append(int(phi.resultant(h)))
    return raw, int(h.resultant(g))


def exact_packet_values(n, ds):
    L = lcm(*range(1, n + 1))
    a = [L] + [L // i for i in range(1, n + 1)]
    values = []
    for d in ds:
        phi = ZP.cyclotomic(d)
        folded = ZP([sum(a[i::d]) for i in range(d)])
        values.append(int(phi.resultant(folded % phi)))
    return values


def no_tree_control():
    n = 21**2
    strict_q3(n)
    ds = [d for d in range(2, n + 1) if n % d == 0]
    assert ds == [3, 7, 9, 21, 49, 63, 147, 441]
    r = exact_packet_values(n, ds)
    assert all(v > 0 for v in r)
    assert [v.bit_length() for v in r] == [
        1269, 3809, 3810, 7621, 26669, 22861, 53340, 160018
    ]
    assert all(gcd(x, y) == 1 for x, y in combinations(r, 2))
    cols = []
    for p in (149, 151, 163, 179, 181, 191, 11):
        raw, full = projected(n, p, ds)
        assert bits(r, p) == bits(raw, p)
        assert bit(prod(r), p) == bit(full, p) == 0
        cols.append(bits(r, p))
    assert cols == [15, 29, 65, 48, 132, 172, 235]
    assert rank([v & 127 for v in cols]) == 7
    print("441: all seven full signs positive; low rank 7; all 28 gcds 1")


def contact_rows(n, p, k, b, prefix2, rows):
    """Verify ALL the contacts, using a gcd, then certify their exact depths."""
    assert n % p and prefix(n, p) == (k, b) and k >= 2
    assert prefix2 * p**(k - 1) < n < (prefix2 + 1) * p**(k - 1)
    x = FP([0, 1], p)
    h = harmonic(p, b)
    g = h.gcd(geom(n, h, p)[0] - 1)
    wanted = FP([1], p)
    for d, z, u in rows:
        assert 1 < z < p and n % d == 0
        assert next(j for j in range(1, p) if pow(z, j, p) == 1) == d
        wanted *= x - z
        w = pow(z, p, p * p)
        assert pow(w, p, p * p) == w and pow(w, d, p * p) == 1
        top = sum(pow(w, i, p * p) * pow(i, -1, p * p) for i in range(1, b + 1))
        lower = sum(pow(z, i, p) * pow(i, -1, p)
                    for i in range(1, prefix2 + 1) if i % p)
        assert top % p == 0 and (top // p + lower) % p == u and u != 0
    assert g == wanted and g.degree() == len(rows)
    return {d for d, _, _ in rows}


def two_tree_control():
    m = 62242503189724334177821901201147136587836426980466485
    n = m * m
    strict_q3(n)
    K = (9, 21, 25)
    Q = (59, 79, 113)
    S = (19, 43, 151)
    assert m % 2 and m % 9 == 0 and m % prod(Q) == 0
    rows = [
        (82, 5, 102, [(3, 7, 15), (9, 17, 10)]),
        (64, 11, 478, [(3, 36, 15), (21, 9, 38)]),
        (48, 9, 1500, [(5, 19, 58), (25, 86, 55)]),
    ]
    support = [contact_rows(n, p, *args) for p, args in zip(S, rows, strict=True)]
    assert support == [{3, 9}, {3, 21}, {5, 25}]
    X = [sum((d in v) << i for i, d in enumerate(K)) for v in support]
    assert X == [1, 2, 4] and all(len(v.difference(K)) == 1 for v in support)
    raw = [projected(n, q, K) for q in Q]
    assert raw == [([44, 48, 11], 22), ([62, 69, 48], 65), ([9, 46, 1], 97)]
    assert [prefix(n, q)[1] for q in Q] == [12, 16, 7]
    for q, (_, full) in zip(Q, raw, strict=True):
        k, b = prefix(n, q)
        assert n > b * q**k and harmonic(q, b)(1) != 0 and bit(full, q) == 0
    M = [bits(v, q) for q, (v, _) in zip(Q, raw, strict=True)]
    Yt = [bits(S, q) for q in Q]  # first tree contribution since X is the identity
    remainder = [a ^ b for a, b in zip(M, Yt, strict=True)]
    assert (M, Yt, remainder) == ([5, 6, 2], [6, 2, 7], [3, 4, 5])
    assert rank(M) == rank(Yt) == rank(remainder) == 3
    print("K = (9,21,25): ranks 3,3,3; contacts", support)
    p = 53
    assert n % p and prefix(n, p)[1] == 2 and n % (p - 1) == 9
    assert 3 * (pow(2, n, p) + 1) % p == 2
    assert bit(2, p) == bit(projected(n, p, K)[1], p) == 1
    print("Independent full witness at 53: raw 2, so NOT residual")
    defect_control(n, K, Q, S, support)


def defect_control(n, K, Q, S, support):
    """A singular six-by-six matrix, with capacity exactly 3 over ALL labels."""
    more = (11, 27, 135)
    T = (67, 163, 271)
    rows = [
        (57, 31, 2128, [(11, 40, 38)]),
        (47, 41, 6722, [(27, 65, 62)]),
        (43, 9, 2532, [(135, 103, 49)]),
    ]
    for p, args, d in zip(T, rows, more, strict=True):
        assert contact_rows(n, p, *args) == {d}
    U = K + more
    # Keep the Q signs; the last three probes are pairs of valuation parities.
    paired = ((67, 271), (163, 271), (67, 163))
    low = dict(zip(S, support, strict=True))
    low.update({p: {d} for p, d in zip(T, more, strict=True)})

    def x(p):
        return sum((d in low[p]) << i for i, d in enumerate(U))

    def y(p):
        return [bit(p, q) for q in Q] + [int(p in pair) for pair in paired]

    raw = [projected(n, q, U) for q in Q]
    assert all(bit(w, q) == 0 for (_, w), q in zip(raw, Q, strict=True))
    M = [bits(v, q) for (v, _), q in zip(raw, Q, strict=True)]
    M += [x(p) ^ x(q) for p, q in paired]
    assert M == [61, 38, 2, 40, 48, 24] and rank(M) == 5
    # Each paired bit also vanishes on the full product: both depths are 1.
    assert all(len(low[p]) == 1 for p in T)
    # Genuine edges cannot use T: each is a singleton on all conductors.
    # Every other label is zero in the last three coordinates. Hence k <= 3.
    # The three genuine S edges still form a low-to-root star. Hence k >= 3.
    assert [x(p) for p in S] == [1, 2, 4]
    assert all(len(low[p].difference(U)) == 1 for p in S)
    assert rank([sum(v << i for i, v in enumerate(y(p))) for p in S]) == 3
    expected = [
        [61, 38, 2, 40, 48, 24],
        [53, 38, 10, 32, 48, 16],
        [53, 38, 10, 32, 32, 0],
        [53, 6, 42, 0, 0, 0],
    ]
    ranks = [rank(M)]
    for p, target in zip(T, expected[1:], strict=True):
        M = [v ^ (x(p) if z else 0) for v, z in zip(M, y(p), strict=True)]
        assert M == target
        ranks.append(rank(M))
    assert ranks == [5, 5, 4, 3]
    print("Nested deletions: ranks", ranks, "k = 3; defects", [r - 3 for r in ranks])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    no_tree_control()
    two_tree_control()
