#!/usr/bin/env python3
"""Exact replay for a single inert place masking every {2,q}-supported probe."""

from math import isqrt, lcm
from time import monotonic

from flint import fmpz_mod_poly_ctx, nmod_poly as Poly

Q, P, B = 167, 1669, 1668


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def harmonic(p, b):
    return Poly([0] + [pow(i, -1, p) for i in range(1, b + 1)], p)


def resultant_euclid(a, b, p):
    """Independently replay the resultant via Euclidean remainders."""
    out = 1
    while b.degree() > 0:
        m, n = a.degree(), b.degree()
        r = a % b
        if not r:
            return 0
        out *= pow(-1, m*n, p) * pow(int(b.leading_coefficient()), m-r.degree(), p)
        out %= p
        a, b = b, r
    return out * pow(int(b[0]), a.degree(), p) % p if b else 0


def regular_setup(p, H, excluded, x):
    modulus = H * excluded
    factors = modulus.factor()[1]
    orders = [p**f.degree() - 1 for f, v in factors if f != x]
    period = lcm(p, p-1, *orders)
    assert all(v <= p for _, v in factors)
    # The exponent period fixes each nonzero primary component.
    # At X, all exponents >=p give zero, not a new unit period.
    return modulus, period


def regular(n, p, H, excluded, x, setup):
    modulus, period = setup
    t = n % period + period
    rem, check = divmod(x.pow_mod(t, modulus) - 1, excluded)
    assert not check and rem.degree() < H.degree()
    rs = int(H.resultant(rem))
    assert rs == resultant_euclid(H, rem, p)
    assert rs
    return rs * pow(int(H.leading_coefficient()),
                    (n - excluded.degree() - rem.degree()) % (p-1), p) % p


def first_digit_setup(x, J):
    ring = fmpz_mod_poly_ctx(P*P)
    f = ring([int(a) for a in J.coeffs()])
    y = ring([0, 1]).pow_mod(P*P, f)
    assert y != 1 and y.pow_mod(Q, f) == 1
    low = sum((y.pow_mod(i, f)*pow(i, -1, P*P) for i in range(1, B+1)),
              ring([])) % f
    inverses = [0] + [pow(i, -1, P) for i in range(1, P)]
    block = [0]*Q
    for i in range(1, P):
        block[i % Q] += inverses[i]
    sums = [sum(block[(t+h) % Q] for h in range(B)) % P for t in range(Q)]
    powers = [y.pow_mod(-t % Q, f) for t in range(Q)]
    assert J == x*x + 903*x + 1
    return ring, f, low, inverses, sums, powers


def divided_digit(c, setup):
    ring, f, low, inverses, sums, powers = setup
    grouped = sums.copy()
    for i in range(1, c+1):
        grouped[(i-B) % Q] += inverses[i]
    literal = [0]*Q
    for i in range(1, B*P+c+1):
        literal[i % Q] += inverses[i % P]
    assert [a % P for a in grouped] == [a % P for a in literal]
    W = (low + P * sum((z*(a % P) for z, a in zip(powers, grouped)),
                       ring([]))) % f
    assert W and all(int(a) % P == 0 for a in W.coeffs())
    return Poly([int(a)//P for a in W.coeffs()], P)


def qpart(T):
    s = 0
    while not T % Q:
        T //= Q
        s += 1
    return s


def verify():
    start = monotonic()
    assert prime(Q) and prime(P) and prime(19)
    assert Q % 24 == 23 and P % 8 == 5
    assert P % Q == Q-1 and pow(P, 2, Q*Q) != 1
    assert pow(2, 834, P) == pow(Q, 834, P) == pow(-Q, 834, P) == P-1
    assert pow(-1, 834, P) == 1
    assert pow(-Q, 9, 19) == 1  # 19 splits in the imaginary field.
    assert B < 2*Q*Q
    x = Poly([0, 1], P)
    H = harmonic(P, B)
    J = x*x + 903*x + 1
    assert pow(903*903-4, 834, P) == P-1
    assert J(1) != 0 and x.pow_mod(Q, J) == 1
    # All primitive q and q² roots: the extraneous root 1 is removed.
    assert H.gcd(x.pow_mod(Q*Q, H)-1) == (x-1)*J
    geom = regular_setup(P, H, (x-1)*J, x)
    digits = first_digit_setup(x, J)
    cases = (
        (56095, 828377, 77383, 4, (944, 735), 1101, 360, 1287, 1),
        (86647, 1279551, 119530, 203, (223, 1611), 1094, 1315, 1575, P-1),
    )
    for a,k,e,c,coef,v,r,u,sign in cases:
        n = Q**(2*a)
        power = P**e
        M = 1 << k
        assert 3*M < 2*n and 4*n < 7*M
        assert n//power == B and n*P//power == B*P+c
        assert 2*a >= qpart(geom[1])
        digit = divided_digit(c, digits)
        assert tuple(map(int, digit.coeffs())) == coef
        ra, rb = coef
        assert int(J.resultant(digit)) == (ra*ra-903*ra*rb+rb*rb) % P == v
        assert regular(n, P, H, (x-1)*J, x, geom) == r
        assert (n*v*r) % P == u and pow(u, 834, P) == sign
        print(f"a={a}: digit={digit}, norm={v}, regular={r}, unit={u}, chi={1 if sign == 1 else -1}")

        if a == 56095:
            ell = 19
            y = Poly([0, 1], ell)
            T = harmonic(ell, 4)
            assert n//ell**195007 == 4 and T(1) != 0
            assert T.gcd(y.pow_mod(n, T)-1).degree() == 0
            alt = regular_setup(ell, T, y-1, y)
            assert 2*a >= qpart(alt[1])
            angular = n * regular(n, ell, T, y-1, y, alt) % ell
            assert angular == 12 and pow(angular, 9, ell) == ell-1
            print("p=19 contact free, rational angular unit =", angular)
    print(f"Exact replay: {monotonic()-start:.2f}s")


if __name__ == "__main__":
    verify()
