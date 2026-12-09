#!/usr/bin/env python3
"""Exact independent finite controls for the depth-versus-prime-size budget."""

from itertools import product
from math import gcd, isqrt, lcm, prod

import sympy as s
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.galoistools import gf_gcd, gf_strip
from sympy.polys.domains import ZZ

x = s.Symbol("x")


def vp(a, p):
    assert a
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e


def max_power(n, p):
    power = 1
    while power * p <= n:
        power *= p
    return power


def complete_reduced_coeffs(n, p):
    """Build the normalized polynomial from every denominator index."""
    pw = max_power(n, p)
    cs = [pw % p]
    for j in range(1, n + 1):
        pp = p**vp(j, p)
        cs.append((pw//pp) * pow(j//pp, -1, p) % p)
    return cs


def deg_gcd(a, b, p):
    return len(gf_gcd(gf_strip(a[::-1]), gf_strip(b[::-1]), p, ZZ)) - 1


def triangle_bound(n):
    t = int(s.integer_nthroot(4*n, 3)[0])
    a, c, z = t*t//4, t, 3*t//2 - 1
    d = 2*a
    assert (a > 0 and a*c <= n and d <= n and z >= c-1
            and a*(c*(z+1)-c*(c-1)//2) > a*d + d*(d-1)//2)
    return (a-1+n*z)//d


def check_leading_layers():
    cells = positive = upper = defect_checks = 0
    for n in (9, 25, 49, 81, 121, 225, 441):
        q = isqrt(n)
        prime_square = s.isprime(q)
        ds = list(map(int, s.divisors(n)[1:]))
        phi = {d: [int(y) for y in s.Poly(s.cyclotomic_poly(d, x), x).all_coeffs()][::-1]
               for d in ds}
        extra = {9: (1531,), 25: (4572551, 19970551)}.get(n, ())
        ps = (*map(int, s.primerange(2, 2*n + 101)), *extra)
        for p in ps:
            if n % p == 0:
                continue
            a = complete_reduced_coeffs(n, p)
            g = deg_gcd(a, [1]*n, p)
            if p <= n:
                m = n//max_power(n, p)
                assert g <= m-1
                h = [0] + [pow(j, -1, p) for j in range(1, m+1)]
                assert g == deg_gcd(h, [1]*n, p)
            else:
                assert g <= triangle_bound(n)
            if g:
                parts = [deg_gcd(a, phi[d], p) for d in ds]
                assert g == sum(parts)
                for d, degree in zip(ds, parts):
                    if degree:
                        assert degree % int(s.n_order(p, d)) == 0
                        if p > n:
                            rad = prod(s.factorint(d))
                            b = int(s.n_order(p, rad))
                            gd = gcd(d, pow(p, b, d)-1)
                            defect = d//gd
                            assert defect*defect < n
                            lam = lcm(*(q-1 for q in s.factorint(n)))
                            assert pow(p, lam, gd) == 1
                            defect_checks += 1
                if prime_square and parts[-1]:
                    assert pow(p, q-1, n) == 1
                    upper += 1
                positive += 1
            cells += 1
        if prime_square:
            good = [a for a in range(n) if pow(a, q-1, n) == 1]
            assert len(good) == q-1
            for pmax in (n, 2*n+19, 7*n+1):
                count = sum(v % n in good for v in range(pmax+1))
                assert count <= (q-1)*(pmax//n+1)
    assert positive and upper and defect_checks
    return cells, positive, upper, defect_checks


def norm_pair(n, d):
    phi = s.Poly(s.cyclotomic_poly(d, x), x, domain=s.ZZ)
    ell = lcm(*range(1, n+1))
    cs, cc = [0]*d, [0]*d
    cs[0] = cc[0] = ell
    for j in range(1, n+1):
        cs[j % d] += ell//j
        cc[-j % d] += ell//j
    a, ac = (s.Poly.from_list(z[::-1], x, domain=s.ZZ).rem(phi) for z in (cs, cc))
    r = abs(int(phi.resultant(a)))
    deg = phi.degree()
    columns = []
    for h in (a, ac):
        for j in range(deg):
            u = s.Poly.from_dict({(i+j,): c for (i,), c in h.terms()},
                                 x, domain=s.ZZ).rem(phi)
            columns.append([int(u.nth(i)) for i in range(deg)])
    mat = s.Matrix(columns).T
    assert abs(int(mat[:, :deg].det(method="bareiss"))) == r
    hnf = hermite_normal_form(mat, D=r)
    j = prod(int(hnf[i, i]) for i in range(deg))
    assert r % j == 0
    return r, r//j


def check_actual_orientations():
    tested = nonzero = 0
    for n in (9, 25, 49, 81):
        for d in map(int, s.divisors(n)[1:]):
            r, e = norm_pair(n, d)
            phi = [int(y) for y in s.Poly(s.cyclotomic_poly(d, x), x).all_coeffs()][::-1]
            for p in map(int, s.primerange(2, 3*n)):
                if n % p == 0:
                    continue
                vr, ve = vp(r, p), vp(e, p)
                gd = deg_gcd(complete_reduced_coeffs(n, p), phi, p)
                assert 0 <= ve <= vr
                assert (vr > 0) == (gd > 0)
                assert (vr-ve) % 2 == 0
                nonzero += ve > 0
                tested += 1
    assert nonzero
    return tested, nonzero


def root_depth(n, d, p, r, digits=5):
    """Evaluate at a genuine split Teichmueller root, with exact termination."""
    root = r
    mod = p
    assert pow(root, d, p) == 1 and s.n_order(root, p) == d
    for _ in range(1, digits):
        new_mod = p*mod
        dis = (pow(root, d, new_mod)-1)//mod
        delta = (-dis*pow(d*pow(root, d-1, p), -1, p)) % p
        root += mod*delta
        mod = new_mod
        assert pow(root, d, mod) == 1
    pw = max_power(n, p)
    a = pw
    for j in range(1, n+1):
        pp = p**vp(j, p)
        a += (pw//pp) * pow(j//pp, -1, mod) * pow(root, j, mod)
    a %= mod
    assert a
    return vp(a, p)


def check_hard_depth():
    n, d, p, root = 13225, 5, 11, 9
    t = 2**(n.bit_length()-1)
    assert 6*t <= 4*n < 7*t and n % p
    up = root_depth(n, d, p, root)
    down = root_depth(n, d, p, pow(root, -1, p))
    assert up >= 2 and down == 0, (up, down)
    # This independently audits a true unpaired repeated depth.  The
    # conductor 5 is not presented as a member of #449's asymptotic block.
    return n, d, p, up, down


def check_composite_residue_classes():
    checks = 0
    for n in (9, 25, 81, 225, 441, 729, 11025):
        primes = tuple(map(int, s.factorint(n)))
        lam = lcm(*(p-1 for p in primes))
        c = prod((p-1)*p**vp(lam, p) for p in primes)
        for m in map(int, s.divisors(n)):
            count = sum(pow(t, lam, m) == 1 % m for t in range(m))
            assert count <= c
            checks += 1
        if len(primes) == 1:
            q = primes[0]
            a = vp(n, q)
            for b in range(a//2+1, a+1):
                modulus = q**(b-a//2+1)
                good = sum(pow(t, q-1, modulus)==1 for t in range(modulus))
                assert good == q-1
                checks += 1
    return checks


def check_weighted_sums():
    cases = 0
    for a in product(range(1, 5), repeat=3):
        for f in product(range(1, 5), repeat=3):
            e = sum(x*y for x, y in zip(a, f))
            first = sum(f)
            odd = sum(y for x, y in zip(a, f) if x % 2)
            no_repeat = (2*sum(y//2 for x, y in zip(a, f) if x % 2)
                         + 2*(sum(bool(x % 2 and y % 2) for x, y in zip(a, f))//2))
            assert no_repeat <= odd <= first
            for d in (1, 2, 3, 4):
                assert e <= d*first + sum(y*max(0, x-d) for x, y in zip(a, f))
                cases += 1
    return cases


if __name__ == "__main__":
    print("actual gcd rows / nonempty / prime-square upper / defects:", check_leading_layers(), flush=True)
    print("exact ideal and norm rows / unpaired positive:", check_actual_orientations(), flush=True)
    print("hard deep control n,d,p,depth,inverse:", check_hard_depth(), flush=True)
    print("residue-class arithmetic controls:", check_composite_residue_classes(), flush=True)
    print("weighted finite controls:", check_weighted_sums(), flush=True)
    print("PASS: depth-prime-size budget checks")
