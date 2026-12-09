#!/usr/bin/env python3
"""Exact arithmetic replay for examples of the unpaired norm mass bound."""
from collections import defaultdict
from itertools import product
from math import lcm, prod

import sympy as s
from sympy.matrices.normalforms import hermite_normal_form

x = s.Symbol("x")


def mult_matrix(poly, phi):
    columns = []
    for k in range(phi.degree()):
        r = shift(poly, k, phi)
        columns.append([int(r.nth(i)) for i in range(phi.degree())])
    return s.Matrix(columns).T


def shift(poly, power, phi):
    return s.Poly.from_dict({(i[0] + power,): z for i, z in poly.terms()},
                            x, domain=s.ZZ).rem(phi)


def build(n, d):
    phi = s.Poly(s.cyclotomic_poly(d, x), x, domain=s.ZZ)
    den = lcm(*range(1, n + 1))
    pp, pm = [0] * d, [0] * d
    pp[0] = pm[0] = den
    for j in range(1, n + 1):
        pp[j % d] += den // j
        pm[-j % d] += den // j
    a = s.Poly.from_list(pp[::-1], x, domain=s.ZZ).rem(phi)
    ac = s.Poly.from_list(pm[::-1], x, domain=s.ZZ).rem(phi)
    return phi, a, ac


def bands(n):
    for p in map(int, s.primerange(2, n + 1)):
        pw = p
        while pw * p <= n:
            pw *= p
        if 2 * pw > n:
            yield p, pw


def check(n, d):
    phi, a, ac = build(n, d)
    ma, mc = mult_matrix(a, phi), mult_matrix(ac, phi)
    r = abs(int(ma.det(method="bareiss")))
    assert r != 0 and r == abs(int(phi.resultant(a)))
    hnf = hermite_normal_form(ma.row_join(mc), D=r)
    assert hnf.shape == ma.shape
    j = abs(prod(int(hnf[k, k]) for k in range(hnf.rows)))
    assert r % j == 0
    # HNF's columns lie in the generated ideal by construction. Check that
    # each original multiplication column reduces integrally against them.
    assert all(v.q == 1 for v in hnf.inv() * ma.row_join(mc))
    invpair_free = r // j
    groups = defaultdict(list)
    for p, pw in bands(n):
        groups[pw % d].append(p)
    strict_improvement = False
    for c, ps in groups.items():
        b = prod(ps)
        difference = a - shift(ac, (2*c) % d, phi)
        quotient = difference.exquo_ground(b)
        assert quotient and all(r % p for p in ps)
        nd = abs(int(phi.resultant(quotient)))
        assert nd > 0 and nd % j == 0
        assert b**phi.degree() * nd <= 2**phi.degree() * r
        assert b**phi.degree() <= 2**phi.degree() * invpair_free
        strict_improvement |= b > max(p for ps1 in groups.values() for p in ps1)
    return strict_improvement


def lattice_check(n, d):
    phi, a, ac = build(n, d)
    ps = list(map(int, s.primerange(n // 2 + 1, n + 1)))
    checked = 0
    ma, mc = mult_matrix(a, phi), mult_matrix(ac, phi)
    r = abs(int(phi.resultant(a)))
    hnf = hermite_normal_form(ma.row_join(mc), D=r)
    e = r // prod(int(hnf[j, j]) for j in range(hnf.rows))
    for k in range(1, min(phi.degree() // 2, 16) + 1):
        if not any(k <= 2 * p % d <= phi.degree() - k for p in ps):
            continue
        modulus = prod(ps)
        weights = []
        for p in ps:
            dist = min(2 * p % d, -2 * p % d)
            weight = max(0, k - dist)
            weights.append(p**weight)
        w = prod(weights)
        h = int(s.integer_nthroot(modulus**(2*k) // w, 2*k)[0])
        assert h**(2*k) * w <= modulus**(2*k) < (h+1)**(2*k) * w
        mat = ma[:, :k].row_join(mc[:, :k])
        for p in ps:
            dist = min(2 * p % d, -2 * p % d)
            assert rank_mod(mat, p) <= 2*k - max(0, k - dist)
            if k <= 2 * p % d <= phi.degree() - k:
                assert rank_mod(mat, p) == 2*k
        # Exact comparison without taking a real exponent.
        assert e**(2*k) * (2*k)**(2*k*phi.degree()) >= w**phi.degree()
        checked += 1
    return checked


def rank_mod(matrix, p):
    m = [[int(x) % p for x in row] for row in matrix.tolist()]
    i = 0
    for j in range(matrix.cols):
        piv = next((r for r in range(i, matrix.rows) if m[r][j]), None)
        if piv is None:
            continue
        m[i], m[piv] = m[piv], m[i]
        inv = pow(m[i][j], -1, p)
        for r in range(i + 1, matrix.rows):
            c = m[r][j] * inv
            if c:
                m[r] = [(x - c*y) % p for x, y in zip(m[r], m[i])]
        i += 1
    return i


def exact_short_vector_control():
    # This control exercises a completely explicit CRT grid and the division
    # into the actual pair ideal, not just the count of coefficient vectors.
    n, d, k, p = 25, 25, 2, 13
    phi, a, ac = build(n, d)
    t = 2*p % d
    w = max(0, k - min(t, d-t))
    assert w == 1
    h = int(s.integer_nthroot(p**(2*k-w), 2*k)[0])
    mat = mult_matrix(a, phi)[:, :k].row_join(mult_matrix(ac, phi)[:, :k])
    assert any(k <= 2*q % d <= phi.degree()-k for q in s.primerange(n//2+1, n+1))
    seen = {}
    rows = [[int(c) % p for c in row] for row in mat.tolist()]
    for v in product(range(h+1), repeat=2*k):
        key = tuple(sum(x*y for x,y in zip(row,v)) % p for row in rows)
        if key not in seen:
            seen[key] = v
            continue
        diff = [x-y for x, y in zip(v, seen[key])]
        elt = mat * s.Matrix(diff)
        assert any(elt) and all(c % p == 0 for c in elt)
        hnf = hermite_normal_form(mult_matrix(a, phi).row_join(mult_matrix(ac, phi)),
                                  D=abs(int(phi.resultant(a))))
        assert all(c.q == 1 for c in hnf.inv() * (elt / p))
        return
    raise AssertionError("grid should have a collision")


def large_rank_budget_control():
    # This tests the arithmetic in a larger hard quarter; no large norm is
    # constructed and no nonsquareness claim is made for this control.
    for q in s.primerange(200, 400):
        n = d = int(q)**2
        t = 2**(n.bit_length()-1)
        if 6*t <= 4*n < 7*t:
            break
    else:
        raise AssertionError("hard square control not found")
    k = int(s.totient(d)) * 2 // 5
    ps = list(map(int, s.primerange(n//2+1, n+1)))
    assert any(k <= (2*p % d) <= int(s.totient(d))-k for p in ps)
    weights = [max(0, k-min(2*p % d, -2*p % d)) for p in ps]
    b = max(p for p, _ in bands(n))
    # Each of 16 primes contributes at least p^(k/2), so
    # W^(1/(2k)) > (n/2)^4 > k*b without constructing W.
    assert sum(2*w >= k for w in weights) >= 16
    assert (n//2)**4 > k*b
    return n


def main():
    exact_short_vector_control()
    large_n = large_rank_budget_control()
    exact_cells = [(n, d) for n in (3, 5, 9, 15, 25, 27, 45, 49, 63, 81)
                   for d in s.divisors(n) if d > 1]
    improved = [(n, d) for n, d in exact_cells if check(n, d)]
    assert (81, 3) in improved
    nonvanishing_cells = 0
    for n in range(3, 104, 2):
        for d in s.divisors(n)[1:]:
            phi, a, ac = build(n, d)
            for m in range(d):
                assert a - shift(ac, m, phi)
                nonvanishing_cells += 1
    lattice_cells = sum(lattice_check(n, d) for n, d in exact_cells)
    assert lattice_cells > 0
    print(f"PASS: {len(exact_cells)} exact HNF/independent resultant norm pairs, "
          f"{nonvanishing_cells} shifted nonvanishing controls; "
          f"strict CRT gain in {len(improved)} actual cells; "
          f"{lattice_cells} exact lattice-rank and mass-bound cells; "
          f"one reconstructed nonzero short vector and strict budget n={large_n}")


if __name__ == "__main__":
    main()
