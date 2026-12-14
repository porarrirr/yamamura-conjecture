"""Exact two-minor barrier at p > n, with leading and ramified checks for p <= n.

Run with Python 3.12 and python-flint 0.9.0. No sampled primes are used.
See research/strategies/periodic-cauchy-fibres.md for the proof.
"""

from math import isqrt, prod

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


def main():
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
