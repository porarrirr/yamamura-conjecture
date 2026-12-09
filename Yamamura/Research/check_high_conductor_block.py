#!/usr/bin/env python3
"""Exact finite controls for the prime-to-degree high-conductor block proof."""

from fractions import Fraction
from math import gcd, isqrt, lcm, prod

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

x = sp.Symbol("x")


def count_valuations(n, p):
    if not n:
        raise ValueError("zero valuation argument")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def largest_power_exponent(n, p):
    out = 0
    while n >= p:
        out += 1
        n //= p
    return out


def trim(part, n):
    for p in sp.factorint(n):
        part //= p ** count_valuations(part, p)
    return part


def norm_pair(n, d, need_index=False):
    phi = sp.Poly(sp.cyclotomic_poly(d, x), x, domain=sp.ZZ)
    ell = lcm(*range(1, n + 1))
    a, b = [0] * d, [0] * d
    a[0] = b[0] = ell
    for i in range(1, n + 1):
        a[i % d] += ell // i
        b[-i % d] += ell // i
    a = sp.Poly.from_list(a[::-1], x, domain=sp.ZZ).rem(phi)
    r = abs(int(phi.resultant(a)))
    assert r
    if not need_index:
        return r, None
    b = sp.Poly.from_list(b[::-1], x, domain=sp.ZZ).rem(phi)
    dim = phi.degree()
    cols = []
    for q in (a, b):
        for j in range(dim):
            shifted = sp.Poly.from_dict({(i + j,): c for (i,), c in q.terms()},
                                        x, domain=sp.ZZ).rem(phi)
            cols.append([int(shifted.nth(i)) for i in range(dim)])
    full = sp.Matrix(cols).T
    assert abs(int(full[:, :dim].det(method="bareiss"))) == r
    h = hermite_normal_form(full, D=r)
    j = prod(int(h[k, k]) for k in range(dim))
    assert r % j == 0
    return r, r // j


def norm_mod_p(n, d, p, precision):
    # Evaluate the actual normalized polynomial p^e F_n; the factor L/p^e
    # is a p-unit, so the norm has the same p-adic valuation.
    modulus = p**precision
    e = largest_power_exponent(n, p)
    phi = sp.Poly(sp.cyclotomic_poly(d, x), x, domain=sp.ZZ)
    cs = [0] * d
    cs[0] = p**e
    for i in range(1, n + 1):
        v = count_valuations(i, p)
        cs[i % d] += p**(e-v)*pow(i//p**v, -1, modulus)
    q = sp.Poly.from_list([a % modulus for a in cs[::-1]], x, domain=sp.ZZ).rem(phi)
    residue = int(phi.resultant(q)) % modulus
    assert residue, (n, d, p, precision)
    return count_valuations(residue, p)


def check_ramified():
    profiles, positive, p3_cases = 0, 0, 0
    for n in (9, 25, 27, 45, 49, 63, 81, 105, 121, 225, 441):
        fac = sp.factorint(n)
        for d in map(int, sp.divisors(n)):
            if d <= 1 or sp.totient(d) > 36:
                continue
            if not all(d % p == 0 for p in fac):
                continue
            r, _ = norm_pair(n, d)
            for p, a in fac.items():
                j = count_valuations(d, p)
                e = largest_power_exponent(n, p)
                cap = int(sp.totient(d)) * (e + a - 2*j + 3)
                v = count_valuations(r, p)
                assert v < cap, (n, d, p, v, cap)
                profiles += 1
                positive += v > 0
                p3_cases += p == 3
    wild = []
    for n, d, p, precision in ((225, 3, 3, 12), (3025, 55, 11, 18), (12321, 111, 37, 42)):
        # The two latter conductors have full prime support. At p=3 the
        # first control independently exercises the wild-only identity case.
        j, a = count_valuations(d, p), count_valuations(n, p)
        e = largest_power_exponent(n, p)
        v = norm_mod_p(n, d, p, precision)
        assert 0 < v < int(sp.totient(d)) * (e + a - 2*j + 3)
        wild.append(v)
    assert p3_cases
    return profiles, positive, p3_cases, tuple(wild)


def check_moment():
    cells = 0
    for n in range(2, 351):
        fac = sp.factorint(n)
        u = {p: Fraction(p + 1, p) for p in fac}
        finite_product = prod(1 + (1 - 1/u[p]) * sum((u[p]/p)**j
                                                      for j in range(1, a + 1))
                              for p, a in fac.items())
        by_gcd = Fraction(0)
        h = {}
        for d in map(int, sp.divisors(n)):
            h[d] = prod(u[p]**count_valuations(d, p) for p in fac)
        for v in range(n):
            by_gcd += h[gcd(n, v)] / n
        assert finite_product == by_gcd
        for y in (2, 3, 5, 7, 11):
            # Integer exponent delta=1 checks the finite Markov inequality
            # directly. The different rational u_p above audit the full CRT
            # moment identity without floating arithmetic.
            lhs = sum(int(sp.totient(d)) for d in sp.divisors(n) if n >= y*d)
            eg = sum(gcd(n, v) for v in range(n))
            assert y * lhs <= eg
            cells += 1
    return cells


def overlap(x, d, k):
    t = x % d
    return max(0, k - min(t, d - t))


def check_periodic_and_weight():
    cells = 0
    for n in range(3, 312, 2):
        phi = int(sp.totient(n))
        fac = sp.factorint(n)
        weight = sum(n//d * int(sp.totient(d))**2
                     for d in sp.divisors(n) if all(d % p == 0 for p in fac))
        assert weight == n * phi * prod(1 - Fraction(1, p**a) for p, a in fac.items())
        for d in map(int, sp.divisors(n)):
            if d <= 1:
                continue
            k = max(1, int(sp.totient(d))//3)
            assert sum(overlap(t, d, k) for t in range(n, 2*n)) == n//d*k*k
            cells += 1
    # A strict, exact effect of using interior periods at a hard composite
    # square. Only finite weights are tested, not actual nonsquareness.
    n, d = 441, 147
    k = int(sp.totient(d))//3
    ps = list(map(int, sp.primerange(n//2 + 1, n + 1)))
    assert 6 * 2**(n.bit_length()-1) <= 4*n < 7 * 2**(n.bit_length()-1)
    assert any(k <= 2*p % d <= int(sp.totient(d))-k for p in ps)
    extra = [p for p in ps if n + k <= 2*p <= 2*n-k and overlap(2*p, d, k)]
    assert extra
    return cells, min(extra)


def check_small_prime_cutoff():
    checks = orbit_rows = active_rows = 0
    for b in range(3, 32, 2):
        n = b*b
        for p in (2, 3, 5, 7, 11):
            if n % p == 0:
                continue
            e = largest_power_exponent(n, p)
            m = n//p**e
            # Construct p^e F_n mod p independently from all coefficients,
            # rather than supplying the predicted leading-band formula.
            cs = [0]*(n+1)
            for j in range(1, n+1):
                v = count_valuations(j, p)
                cs[j] = (p**(e-v) * pow(j//p**v, -1, p)) % p
            q = sp.Poly.from_list(cs[::-1], x, modulus=p)
            profiles = []
            for d in map(int, sp.divisors(n)[1:]):
                phi = sp.Poly(sp.cyclotomic_poly(d, x), x, modulus=p)
                g = sp.gcd(q, phi).degree()
                if p == 2 or d >= p**(p-2):
                    assert g == 0, (n, p, d, m)
                    checks += 1
                if g:
                    f = int(sp.n_order(p, d))
                    assert g % f == 0
                    profiles.append((d, g, g//f))
            for y in (2, 4, 8):
                active = [(g, r) for d, g, r in profiles if n < y*d]
                assert sum(g for g, _ in active) <= m-1
                z = sum(r for _, r in active)
                if z:
                    assert n**z < y**z * p**(m-1)
                orbit_rows += 1
                active_rows += bool(z)
    # Nontrivial order-five activation in the second band, not excluded
    # by the cutoff; avoids mistakenly asserting near-band nonsingularity.
    assert norm_mod_p(25, 5, 11, 12) > 0
    assert active_rows
    return checks, orbit_rows, active_rows


def check_actual_quotient():
    # For small actual square degrees, compare R, E and their prime-to-n
    # parts with exact index computations in each conductor.
    cells, implications = 0, 0
    for n in (9, 25, 49, 81):
        data = {int(d): norm_pair(n, int(d), True)
                for d in sp.divisors(n) if d > 1}
        for y in (2, 4, 6, 10):
            hi = prod(trim(e, n) for d, (_, e) in data.items() if n < y*d)
            lo = prod(trim(e, n) for d, (_, e) in data.items() if n >= y*d)
            u = hi // gcd(hi, lo)
            p = trim(prod(r for r, _ in data.values()), n)
            # Every conjugate index discarded from the full product is square
            # after stripping ramified primes, irrespective of the block.
            assert p % (hi*lo) == 0
            j = p // (hi*lo)
            assert isqrt(j)**2 == j
            if isqrt(p)**2 == p:
                assert isqrt(u)**2 == u
                implications += 1
            cells += 1
    for x0 in range(1, 90):
        for y0 in range(1, 90):
            if isqrt(x0*y0)**2 == x0*y0:
                u = x0 // gcd(x0, y0)
                assert isqrt(u)**2 == u
                implications += 1
    assert implications
    return cells, implications


if __name__ == "__main__":
    print("moment tail cells:", check_moment(), flush=True)
    print("periodic totient cells / strict interior prime:", check_periodic_and_weight(), flush=True)
    print("ramified profiles / positive / p=3:", check_ramified(), flush=True)
    print("small-prime exclusions / orbit rows / active rows:", check_small_prime_cutoff(), flush=True)
    print("actual quotient cells / true square implications:", check_actual_quotient(), flush=True)
    print("PASS: exact high-conductor block controls")
