"""Exact exterior divisors and independent tame Frobenius support checks."""
from functools import cache
from itertools import combinations
from math import comb, gcd, lcm, prod
from time import monotonic

from flint import fmpz_mat, nmod_poly
from sympy import cyclotomic_poly, factorint, n_order, primerange


def harmonic(b):
    l = lcm(*range(1, b + 1))
    return [l // j for j in range(1, b + 1)]


def exterior_cert(b, f):
    """Columns containing last index are scaled by the leading coefficient."""
    coeff = harmonic(b)
    m, a = b - 1, coeff[-1]
    positions = list(combinations(range(m), f))
    index = {s: i for i, s in enumerate(positions)}
    matrix = fmpz_mat(len(positions), len(positions))
    for col, subset in enumerate(positions):
        if subset[-1] < m - 1:
            matrix[col, col] += 1
            row = index[tuple(j + 1 for j in subset)]
            matrix[row, col] -= 1
        else:
            matrix[col, col] += a
            shifted = tuple(j + 1 for j in subset[:-1])
            for j in range(m):
                if j not in shifted:
                    row = index[tuple(sorted((*shifted, j)))]
                    sign = (-1) ** sum(k > j for k in shifted)
                    matrix[row, col] += sign * coeff[j]
    return int(matrix.det())


def prime_order(p, d):
    f, r = 1, p % d
    while r != 1:
        r = r * p % d
        f += 1
    return f


def support(q, p, b):
    """Return the actual harmonic support at conductors q and q^2."""
    c = nmod_poly(harmonic(b), p)
    x = nmod_poly([0, 1], p)
    xq = x.pow_mod(q, c)
    low = c.gcd(xq - 1)
    assert low.gcd(x - 1).degree() <= 1
    lower_deg = low.degree() - int(c(1) == 0)
    total_deg = c.gcd(xq.pow_mod(q, c) - 1).degree() - int(c(1) == 0)
    return lower_deg, total_deg - lower_deg


def literal_support(q, p, b):
    """Different power path: build each conductor and gcd directly."""
    n = q * q
    e, power = 0, 1
    while power * p <= n:
        e += 1
        power *= p
    assert b == n // power
    normalized = nmod_poly(
        [0] + [0 if j % power else pow(j // power, -1, p)
               for j in range(1, n + 1)], p
    )
    phi_q = nmod_poly([1] * q, p)
    phi_qq = nmod_poly([int(j % q == 0) for j in range(n - q + 1)], p)
    return normalized.gcd(phi_q).degree(), normalized.gcd(phi_qq).degree()


def q3(q):
    n = q * q
    scale = 1 << (n.bit_length() - 1)
    return 3 * scale <= 2 * n and 4 * n < 7 * scale


def exhaustive_panels(certs):
    """All tame below-degree rows, q<=199 and 2<=b<=18; seek true odd f."""
    checked, hits = 0, []
    for q in primerange(3, 200):
        n = q * q
        for p in primerange(3, n):
            if p == q:
                continue
            power = p
            while power * p <= n:
                power *= p
            b = n // power
            if not 2 <= b <= 18:
                continue
            if p <= b:
                raise AssertionError((n, p, b))
            degs = support(q, p, b)
            checked += 1
            for d, degree in zip((q, n), degs):
                if degree == 0 or p % q == 1:
                    continue
                f = prime_order(p, d)
                assert 2 <= f <= degree < b and degree % f == 0
                if b <= 10:
                    for j in range(f, degree + 1, f):
                        assert certs[b, j] % p == 0
                    if not f % 2:
                        assert certs[b, 2] % p == 0
                hits.append((q, p, b, d, f, degree, q3(q)))
    return checked, hits


@cache
def factor_candidates(n):
    fac = {int(k): int(v) for k, v in factorint(n).items()}
    assert prod(k**v for k, v in fac.items()) == n
    for k in fac:
        prime_certificate(k)
    return fac


@cache
def prime_certificate(n):
    """Recursively check complete n-1 Lucas certificates, independently of
    whether the factorizer labels a large integer probable prime."""
    if n == 2:
        return
    fs = factor_candidates(n - 1)
    for p in fs:
        for a in range(2, min(n, 10000)):
            if pow(a, n - 1, n) == 1 and gcd(pow(a, (n - 1)//p, n)-1, n) == 1:
                break
        else:
            raise AssertionError((n, p))


def complete_small_bands(certs):
    candidates, rows = [], 0
    for b in range(3, 9):
        for f in range(2, b):
            src = 2 if f % 2 == 0 else f
            for p in factor_candidates(abs(certs[b, src])):
                if p <= b:
                    continue
                signed = p**(f//2) + 1 if f % 2 == 0 else int(cyclotomic_poly(f, p))
                for q in factor_candidates(signed):
                    if q <= 2 or q == p or p % q == 1 or int(n_order(p, q)) != f:
                        continue
                    rows += 1
                    n, power, e = q*q, 1, 0
                    while power*p <= n:
                        power *= p
                        e += 1
                    if e and n//power == b:
                        degrees = support(q, p, b)
                        candidates.append((b, f, p, q, e, degrees))
                        assert degrees == (0, 0)
    assert candidates == [(7, 3, 19001, 379, 1, (0, 0))]
    return rows, candidates


def positive_control():
    # An actual odd-length nonreciprocal singular orbit; composite square root.
    b, p, s, a, d = 6, 29, 60099, 6, 871
    fac = nmod_poly([28, 26, 21, 1], p)
    x = nmod_poly([0, 1], p)
    h = nmod_poly(harmonic(b), p)
    assert s*s//p**a == b and gcd(s, p) == 1 and q3(s)
    assert d == 13*67 and s % d == 0 and h % fac == 0
    assert fac.factor()[1] == [(fac, 1)]
    assert x.pow_mod(d, fac) == 1
    assert x.pow_mod(13, fac) != 1 and x.pow_mod(67, fac) != 1
    assert prime_order(p, d) == 3 and exterior_cert(b, 3) % p == 0
    actual = h.gcd(x.pow_mod(s*s, h)-1)
    assert actual == fac and h(1) != 0
    m = p*p
    lifted_ring = nmod_poly([28, 26, 21, 1], m)
    x2 = nmod_poly([0, 1], m)
    z = x2 * (1 - (x2.pow_mod(d, lifted_ring)-1)*pow(d,-1,m)) % lifted_ring
    assert z.pow_mod(d, lifted_ring) == 1
    power = p**(a-1)
    value = nmod_poly([p**a], m)
    for k in range(1, s*s//power + 1):
        coefficient = (pow(k//p, -1, m) if k % p == 0
                       else p*pow(k, -1, m))
        value = (value + coefficient*z.pow_mod(power*k, lifted_ring)) % lifted_ring
    assert list(value) == [551, 203, 29]
    print("actual odd-valuation orbit:", (s*s, p, b, d, 3, str(fac), str(value)))


def split_controls():
    desert_sizes = []
    for q in (7, 29, 41):
        assert q3(q)
        rows = 0
        for p in primerange(2, q*q):
            if p == q:
                continue
            power = p
            while power*p <= q*q:
                power *= p
            b = q*q//power
            if b <= 8:
                rows += 1
                assert literal_support(q, p, b) == (0, 0)
        desert_sizes.append(rows)
    assert desert_sizes == [14, 131, 232]

    # New lower-only odd valuations for the degree of the #682 square-unit
    # p=463 example. Compare direct evaluations after lifting prime torsion.
    q = 461
    assert q3(q)
    n = q*q
    for p, b, z, lift, digit in (
        (41491, 5, 29565, 819684270, 7053),
        (99577, 2, 99575, 1930100989, 98294),
    ):
        assert support(q, p, b) == literal_support(q, p, b) == (1, 0)
        h = nmod_poly(harmonic(b), p)
        x = nmod_poly([0, 1], p)
        assert h.gcd(x.pow_mod(q, h)-1) == x-z
        m = p*p
        assert lift % p == z and pow(lift, q, m) == 1
        value, power = p, lift
        for j in range(1, n+1):
            if j % p:
                coeff = p*pow(j, -1, m)
            else:
                coeff = pow(j//p, -1, m)
            value = (value + coeff*power) % m
            power = (power*lift) % m
        assert value == digit*p
    print("strict-Q3 small-band valuation deserts:", desert_sizes,
          "; two private split witnesses at 461^2")


def main():
    start = monotonic()
    certs = {(b, f): exterior_cert(b, f)
             for b in range(3, 11) for f in range(2, b)}
    for (b, f), c in certs.items():
        a = harmonic(b)[-1]
        assert 0 < abs(c) <= a**comb(b - 2, f - 1) * (b + 1)**comb(b - 1, f)
        if f == b - 1:
            assert c == a * (1 - (-1)**(b - 1) * b)
    print("complete small-band exceptions:", complete_small_bands(certs), flush=True)
    positive_control()
    split_controls()
    count, hits = exhaustive_panels(certs)
    print("rows:", count, "nonsplit hits:", hits, flush=True)
    for q, p, b, *_ in hits[:24]:
        assert literal_support(q, p, b) == support(q, p, b)
    print(f"{len(certs)} exterior determinants; exact Python/FLINT PASS, {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
