"""Exact two-minor barrier at p > n, with leading and ramified checks for p <= n.

Run with Python 3.12 and python-flint 0.9.0. No sampled primes are used.
See research/strategies/periodic-cauchy-fibres.md for the proof.
"""

from functools import lru_cache
from math import gcd, isqrt, prod

from flint import fmpq, fmpq_mat, fmpz, nmod_poly


def integer_product(xs):
    return prod(xs, start=fmpz(1))


def two_minors(t, u, *, direct=False):
    """First and last h extra rows; neither choice assumes the other is nonsingular."""
    assert 3 <= t < u and t % 2 == u % 2 == 1
    n, h = t * u, 2 * (u // t)
    m = u - h
    nodes = [a - t * k for k in range(h + 1) for a in range(t - 1, 0, -1)]
    base, extra = nodes[:m], nodes[m:]
    assert len(extra) >= h

    def entry(r, j):
        return fmpq(1, (r + t * j) % n)

    def weight(r):
        numerator = integer_product(r + t * j for j in range(h, u))
        denominator = integer_product(r - b for b in base if b != r)
        return fmpq(numerator, denominator)

    # For b in the base, adding r to the interpolation set multiplies
    # its weight by 1/(b-r). Compute the common part only once.
    weights = [weight(b) for b in base]
    left = [[w * entry(b, j) for j in range(u if direct else h)]
            for b, w in zip(base, weights)]

    def eliminate(r):
        wr = weight(r)
        row = [wr * entry(r, j) + sum(v[j] / (b - r) for b, v in zip(base, left))
               for j in range(u if direct else h)]
        if direct:
            assert all(x == 0 for x in row[h:])
        return row[:h]

    values = []
    for chosen in (extra[:h], extra[-h:]):
        det = fmpq_mat([eliminate(r) for r in chosen]).det()
        if direct:
            whole = fmpq_mat([[entry(r, j) for j in range(u)] for r in base + chosen])
            tail = fmpq_mat([[entry(r, j) for j in range(h, u)] for r in base])
            assert ((-1)**(m * h) * det * tail.det()
                    == whole.det() * prod(weight(r) for r in chosen))
        assert det != 0
        values.append(abs(det.p))

    common = values[0].gcd(values[1])
    lengths = [v.bit_length() for v in values]
    print(f"n={n} t={t} h={h} bits={lengths} gcd={common}", flush=True)
    return common, lengths


def leading_band(n, p):
    power = p
    while power <= n // p:
        power *= p
    return n // power


def check_seven_bands():
    """After the short-row bound, only these six prime bands need testing."""
    t, n = 7, 7**4
    tested = []
    for p in range(2, n + 1):
        if p == t or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        b = leading_band(n, p)
        if b < (t + 1)**2 // 2:
            continue
        rows = [nmod_poly([pow(j, -1, p) for j in range(a, b + 1, t)], p)
                for a in range(1, t + 1)]
        g = rows[0]
        for row in rows[1:]:
            g = g.gcd(row)
        assert g == 1
        tested.append((p, b))
    print(f"7^4 remaining (prime, band) pairs: {tested}", flush=True)
    assert tested == [(53, 45), (59, 40), (61, 39), (67, 35), (71, 33), (73, 32)]


def check_ramified(n, t):
    """At p | t the selected upper orders retain the prime-to-p part."""
    for p in ((7, 11) if t == 77 else (t,)):
        d = n
        while d % p == 0:
            d //= p
        b = leading_band(n, p)
        h = nmod_poly([0] + [pow(i, -1, p) for i in range(1, b + 1)], p)
        x = nmod_poly([0, 1], p)
        # For t=77 each tested d_upper=77^2 * 3^j retains the other
        # squared factor, so the reduced root cannot be 1.
        target = sum(x**i for i in range(d)) if t == 77 else x**d - 1
        assert h.gcd(target) == 1


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@lru_cache(maxsize=None)
def factors(n):
    out = []
    d = 2
    while d * d <= n:
        a = 0
        while n % d == 0:
            n //= d
            a += 1
        if a:
            out.append((d, a))
        d += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def valuation(n, q):
    a = 0
    while n % q == 0:
        n //= q
        a += 1
    return a


@lru_cache(maxsize=None)
def order(p, n):
    """Use Euler phi and modular powering, not an assumed lifting formula."""
    h = prod((q - 1) * q**(a - 1) for q, a in factors(n))
    assert pow(p, h, n) == 1
    for r, _ in factors(h):
        while h % r == 0 and pow(p, h // r, n) == 1:
            h //= r
    return h


def check_order_cut():
    """Independent finite checks of the order ratio, not a proof by enumeration."""
    primes = [p for p in range(2, 128) if is_prime(p)]
    total = ramified = above = cross = 0
    for m in range(3, 602, 2):
        n = m * m
        fac = factors(m)
        choices = []
        large = []
        candidate = n + 1
        while len(large) < 2:
            if is_prime(candidate):
                large.append(candidate)
            candidate += 1
        for q, a in fac:
            z = max((valuation(r - 1, q) for r, _ in fac if r != q), default=0)
            if a <= z:
                continue
            t, R = q**a, q**(a - z)
            b = m // t
            choices.append(R)
            divisors = [1]
            for r, e in factors(b):
                divisors = [v * r**j for v in divisors for j in range(2 * e + 1)]
            for p in sorted(set(primes + large)):
                if p == q or pow(p, q - 1, q * R) == 1:
                    continue
                if p <= n:
                    if 2 * b <= t + 1:
                        assert 2 * leading_band(n, p) < (t + 1)**2
                    else:
                        assert b * b >= t and n <= b**4 * t
                for e in divisors:
                    ep = e // p**valuation(e, p)
                    assert order(p, t * t * ep) == t * order(p, t * ep)
                    total += 1
                    ramified += int(e != ep)
                    above += int(p > n)
                    cross += int(z > 0)
        best = max(choices)
        assert best >= max(q for q, _ in fac)
        assert all(q**a <= best**2 for q, a in fac)
    counts = total, ramified, above, cross
    print(f"order checks (total, p | e, p > n, z > 0): {counts}", flush=True)
    assert counts == (45484, 1200, 2967, 1227)


def check_lower_witness(q, p, x, digit):
    """Check the lower packet only, using a singleton and the first divided digit."""
    n, u = 9 * q**2, 9 * q
    assert is_prime(p) and n % p != 0 and pow(p, q - 1, q*q) != 1
    assert 1 < x < p and pow(x, u, p) == 1
    scale = 1
    while scale <= n // p:
        scale *= p
    modulus = p * p
    coeff = [0] * u
    coeff[0] = scale % p
    value = scale % modulus
    power = 1
    for j in range(1, n + 1):
        common = gcd(scale, j)
        term = (scale // common) * pow(j // common, -1, modulus)
        coeff[j % u] = (coeff[j % u] + term) % p
        power = power * x % modulus
        value = (value + term * power) % modulus
    assert nmod_poly(coeff, p).gcd(nmod_poly([1] * u, p)) == nmod_poly([-x, 1], p)
    assert value == digit * p and 0 < digit < p
    print(f"lower packet: n={n} p={p} x={x} digit={digit}", flush=True)


def main():
    check_order_cut()
    check_lower_witness(19, 229, 53, 220)
    check_lower_witness(79, 1324158817, 216181932, 408145211)  # #711
    check_lower_witness(109, 9811, 761, 3444)
    check_seven_bands()
    # At small sizes compare every eliminated tail entry and both full
    # determinant identities, including the sign from exchanging blocks.
    for t, u in ((3, 5), (3, 7), (5, 7), (7, 13), (9, 17)):
        common, _ = two_minors(t, u, direct=True)
        for i in range(2, t * u + 1):
            while common % i == 0:
                common //= i
        assert common == 1

    # The full-fibre test, not a discriminant claim. In each case even
    # the unstripped gcd of the two reduced numerators is 1.
    for t, u, expected in (
        (19, 171, [18287, 20908]),
        (77, 693, [105137, 123684]),
        (79, 711, [108293, 117969]),
        (109, 981, [159769, 173168]),
        (7, 343, [147969, 172624]),
    ):
        common, lengths = two_minors(t, u)
        assert common == 1
        assert lengths == expected
        check_ramified(t * u, t)


if __name__ == "__main__":
    main()
