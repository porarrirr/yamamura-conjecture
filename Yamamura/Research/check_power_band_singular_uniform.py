"""Exact finite controls for the power-band singular-prime lemma.
Python 3.13.5, SymPy 1.14.0; no probabilistic tests or floating point.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
import sympy as sp

X = sp.Symbol('x')


@lru_cache(None)
def harmonic(m):
    c = lcm(*range(1, m + 1))
    return c, tuple(c // j for j in range(1, m + 1))


@lru_cache(None)
def norm(m, d):
    _, coeff = harmonic(m)
    h = sp.Poly.from_list(coeff[::-1], X)
    phi = sp.Poly(sp.cyclotomic_poly(d, X), X)
    r = abs(int(phi.resultant(h)))
    assert 0 < r <= sum(coeff) ** int(sp.totient(d))
    return r


def pow_rem(x, k, h):
    a = sp.Poly(1, X, modulus=h.get_modulus()).rem(h)
    x = x.rem(h)
    while k:
        if k & 1:
            a = (a * x).rem(h)
        x = (x * x).rem(h)
        k //= 2
    return a


def geom_rem(x, n, h):
    a = sp.Poly(1, X, modulus=h.get_modulus()).rem(h)
    b = sp.Poly(0, X, modulus=h.get_modulus())
    x = x.rem(h)
    for digit in bin(n)[2:]:
        b = (b + a * b).rem(h)
        a = (a * a).rem(h)
        if digit == '1':
            b = (b + a).rem(h)
            a = (a * x).rem(h)
    return b


def torsion(d, f):
    return prod(gcd(f, (q - 1) * q ** (a - 1))
                for q, a in sp.factorint(d).items())


def exact_order_count(d, f):
    return sum(int(sp.mobius(f // k)) * torsion(d, k)
               for k in sp.divisors(f))


def band(n, p):
    e, q = 1, p
    while q * p <= n:
        e, q = e + 1, q * p
    return e, q, n // q


def harmonic_controls():
    controls = []
    for n, p, expected_r, expected_sign in (
            (49, 1427, 382, 1),
            (25, 2125327, 838592, 1),
            (25, 73, 33, -1)):
        assert p > n and all(p % d for d in range(2, isqrt(p) + 1))
        L = lcm(*range(1, n + 1))
        A = L + sum(L // k for k in range(1, n + 1))
        assert A % p == 0 and gcd(L, p) == 1
        F = sp.Poly.from_list([L // k for k in range(n, 0, -1)] + [L], X, modulus=p)
        G = sp.Poly.from_list([1] * n, X, modulus=p)
        assert F.eval(1) % p == 0 and F.diff().eval(1) % p == L * n % p != 0
        r = int(G.resultant(F)) % p
        assert r == expected_r and pow(r, (p - 1) // 2, p) == expected_sign % p
        controls.append((n, p, r, expected_sign))
    return controls


def audit(limit, max_m):
    counts = defaultdict(int)
    groups = defaultdict(set)
    order_groups = defaultdict(set)
    primes = list(sp.primerange(3, limit + 1))
    for n in range(3, limit + 1, 2):
        divisors = sp.divisors(n)
        s = isqrt(n)
        least = min(sp.factorint(s)) if s * s == n and s > 1 else 0
        for p in primes:
            if p > n or (n > 101 and p * p > n):
                break
            e, q, m = band(n, p)
            if not 2 <= m <= max_m:
                continue
            assert m < p and m * q <= n < (m + 1) * q
            c, coeff = harmonic(m)
            h = sp.Poly.from_list(coeff[::-1], X, modulus=p)
            x = sp.Poly(X, X, modulus=p)
            direct = h.gcd(geom_rem(x, n, h)).degree() > 0
            identity = n % p == 0 and sum(coeff) % p == 0
            degrees = {}
            for d in divisors:
                if d % p == 0:
                    continue
                deg = h.gcd(pow_rem(x, d, h) - 1).degree()
                deg -= sum(v for k, v in degrees.items() if d % k == 0)
                assert deg >= 0
                degrees[d] = deg
                if d > 1 and deg:
                    f = int(sp.n_order(p, d))
                    assert 1 <= f <= m - 1 and deg % f == 0
                    assert norm(m, d) % p ** f == 0
                    order_groups[n, m, e, d, f].add(p)
                    counts['positive_order_checks'] += 1
            assert direct == (identity or any(v for d, v in degrees.items() if d > 1))
            counts['pairs'] += 1
            counts['power_pairs'] += e >= 2
            counts['ramified_pairs'] += n % p == 0
            counts['singular_pairs'] += direct
            counts['identity_singular'] += identity
            if direct:
                groups[n, m, e].add(p)
            if least and p < least and m <= 3:
                assert not direct
                counts['rough_square_controls'] += 1
            if least == s and s * s == n and e >= 2 and m <= 3:
                assert not direct
                counts['prime_square_power_controls'] += 1
            if n <= 81 and e >= 2:
                G = sp.Poly.from_list([1] * n, X, modulus=p)
                scaled = sp.Poly.from_dict({(j * q,): pow(j, -1, p)
                                            for j in range(1, m + 1)}, X, modulus=p)
                full = int(G.resultant(scaled)) % p
                small = int(G.resultant(h)) * pow(c, -(n - 1), p) % p
                assert full == small and (full == 0) == direct
                counts['full_resultant_controls'] += 1
    for (n, m, e, d, f), ps in order_groups.items():
        r = norm(m, d)
        assert r % prod(p ** f for p in ps) == 0
        # Integer-only safe bound on the number in each exact-order residue.
        upper = max(p for p in range(1, isqrt(n) + 1 if e >= 2 else n + 1)
                    if m * p ** e <= n)
        lower = max(p for p in range(1, upper + 1) if (m + 1) * p ** e <= n)
        assert len(ps) <= (1 + (upper - lower) // d) * exact_order_count(d, f)
        counts['order_group_bounds'] += 1
    for n in range(3, limit + 1, 2):
        for k in range(1, max_m):
            assert sum(k ** len(sp.factorint(d)) for d in sp.divisors(n)) == \
                prod(1 + a * k for a in sp.factorint(n).values())
            counts['divisor_weight_controls'] += 1
    print(dict(sorted(counts.items())))
    print('harmonic controls:', harmonic_controls())


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--limit', type=int, default=1201)
    ap.add_argument('--max-m', type=int, default=9)
    args = ap.parse_args()
    audit(args.limit, args.max_m)
