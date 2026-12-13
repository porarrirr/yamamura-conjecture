"""Exact 2-power projections for a fixed prime. Requires python-flint 0.9.0."""

from math import isqrt, lcm
from flint import fmpz, fmpz_poly as Poly
from argparse import ArgumentParser
from time import monotonic


def rotate(a, u, n):
    b = [0]*n
    for j, v in enumerate(a):
        b[(j*u) % n] = v
    return Poly(b)


def mul(a, b, n):
    c = a*b
    return c.truncate(n) + c.right_shift(n)


def orbit(a, u, count, n):
    """Multiply conjugates with exponents 1,u,...,u^(count-1)."""
    if count == 0:
        return Poly([1])
    if count == 1:
        return a
    half = count//2
    b = orbit(a, u, half, n)
    c = mul(b, rotate(b, pow(u, half, n), n), n)
    if count % 2:
        c = mul(c, rotate(a, pow(u, count-1, n), n), n)
    return c


def content(a, q):
    # Z[zeta_q] basis, obtained by eliminating zeta_q^(q-1).
    g = fmpz(0)
    for i in range(q-1):
        g = g.gcd(a[i]-a[q-1])
        if g == 1:
            break
    return g


def short_list(q, low, K=1000):
    """All possible common primes of odd order with p^f = 1+2kq², k ≤ K.
    Only the lower polynomial is used for the final elimination.
    """
    n = q*q
    hits = []
    for k in range(1, K+1):
        if k % 3 == 1:
            continue
        t = 1 + 2*k*n
        p = next((i for i in range(3, isqrt(t)+1, 2) if t % i == 0), t)
        f, u = 0, t
        while u % p == 0:
            f += 1
            u //= p
        if u != 1 or f % 2 == 0 or pow(p, f, q) != 1:
            continue
        if any(pow(p, j, q) == 1 for j in range(1, f)):
            continue
        small = Poly([int(x % p) for x in low])
        if small.resultant(Poly.cyclotomic(q)) % p == 0:
            hits.append((k, p, f))
    return hits


def check(q, mode):
    assert q >= 5 and all(q % j for j in range(2, isqrt(q)+1))
    n = q*q
    assert 6 << (n.bit_length()-1) < 4*n < 7 << (n.bit_length()-1)
    g = next(j for j in range(2, q)
             if len({pow(j, i, q) for i in range(q-1)}) == q-1)
    N = (q-1) & -(q-1)
    h = (q-1)//N
    L = fmpz(lcm(*range(1, n+1)))
    a = Poly([L+L//n]+[L//j for j in range(1, n)])
    low = Poly([sum(a[j] for j in range(i, n, q)) for i in range(q)])
    if mode != 'projection':
        candidates = short_list(q, low)
        print(f"q={q} lower candidates", candidates, flush=True)
        if q in (5, 7, 29, 41, 59):
            assert candidates == ([(15, 751, 1)] if q == 5 else [])
        if mode == 'lower':
            return
    high = orbit(a, 1+q, q, n)
    # The coefficients in every nonzero class modulo q are constant.
    # Such a class vanishes on a primitive q²-th root.
    assert all(high[i] == high[i % q] for i in range(n) if i % q)
    high = Poly([high[i*q] for i in range(q)])
    A, B = (orbit(x, pow(g, N, q), h, q) for x in (low, high))
    coA, coB = (orbit(rotate(x, g, q), g, N-1, q) for x in (A, B))
    ca, cb = content(coA, q), content(coB, q)
    # A common factor of these two products is exactly the penultimate
    # determinantal divisor of multiplication by (A,B).
    both = mul(coA, coB, q)
    delta = content(mul(both, B, q), q).gcd(content(mul(both, A, q), q))
    print(f"q={q} N={N} cA={ca} cB={cb} delta={delta}", flush=True)
    if q in (7, 29, 41, 59):
        assert ca == cb == delta == 1
    if q == 5:
        assert (ca, cb, delta) == (31, 1, 31)
        assert [j for j in range(1, 31) if pow(j, 5, 31) == 1
                and j != 1 and a(j) % 31 == 0] == [2, 4]
        assert Poly.cyclotomic(5).resultant(a) % 31**3 == 16*31**2
        assert Poly.cyclotomic(25).resultant(a) % 31 == 30
        assert Poly.cyclotomic(5).resultant(a) % 751**2 == 126*751
        assert Poly.cyclotomic(25).resultant(a) % 751 == 136
        bits = [pow((1-2**i)*(1-4**i), 15, 31) for i in range(1, 5)]
        assert bits == [30, 1, 1, 30]
    if q in (5, 7):
        # Independent direct norm check, only at the two smallest anchors.
        for j, x, y in ((q, A, coA), (n, B, coB)):
            expected = Poly.cyclotomic(j).resultant(a)
            assert expected > 0
            assert mul(x, y, q) % Poly.cyclotomic(q) == Poly([expected])
    return delta


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--mode', choices=['projection', 'lower', 'both'], default='both')
    parser.add_argument('primes', type=int, nargs='*', default=[5, 7, 29])
    args = parser.parse_args()
    for q in args.primes:
        start = monotonic()
        check(q, args.mode)
        print("seconds", round(monotonic()-start, 3), flush=True)
