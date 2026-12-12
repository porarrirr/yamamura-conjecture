#!/usr/bin/env python3
"""Exact actual controls for the split-content/mismatch character formula.

Requires Python 3.12+ and python-flint 0.9.0. No network access, unmerged
source import, floating point arithmetic, or assumed factorization is used.
The two previously published actual inputs are controls, not new degrees.
"""

from math import isqrt
from time import monotonic

from flint import nmod_poly


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def character(a, p):
    v = pow(int(a) % p, (p - 1) // 2, p)
    assert v in (1, p - 1)
    return 1 if v == 1 else -1


def inverses(p):
    out = [0] * p
    out[1] = 1
    for j in range(2, p):
        out[j] = -(p // j) * out[p % j] % p
    return out


def lifted_digit(n, p, root, inverse):
    """Evaluate p F_n at the unique order-q lift, without iterating to n.

    There are n//p complete denominator blocks and a final short block.
    For denominators divisible by p, retain their exact p^2 inverses.
    For all other terms the prefactor p permits reduction modulo p.
    """
    assert p < n < p * p
    b, tail = divmod(n, p)
    modulus = p * p
    lift = pow(root, p, modulus)
    assert pow(lift, p, modulus) == lift
    power = 1
    value = p
    for j in range(1, b + 1):
        power = power * lift % modulus
        value += power * pow(j, -1, modulus)
    power = 1
    whole = partial = 0
    for j in range(1, p):
        power = power * root % p
        term = power * inverse[j] % p
        whole += term
        if j <= tail:
            partial += term
    geometric = (pow(root, b, p) - 1) * pow(root - 1, -1, p) % p
    value += p * (whole * geometric + pow(root, b, p) * partial)
    value %= modulus
    assert value % p == 0
    return value // p


def complementary_resultant(n, p, contact, polynomial):
    """Res(G/contact, polynomial), G=(X^n-1)/(X-1), via a small quotient."""
    x = nmod_poly([0, 1], p)
    divisor = (x - 1) * contact
    remainder = x.pow_mod(n, divisor * polynomial) - 1
    h, rest = divmod(remainder, divisor)
    assert not rest
    degree = n - 1 - contact.degree()
    # degree is even in these controls, so exchanging resultant arguments
    # has sign +1. The leading coefficient supplies the omitted high degree.
    assert degree % 2 == 0 and h.degree() <= degree
    leading = int(polynomial.leading_coefficient())
    return int(polynomial.resultant(h)) * pow(leading, degree - h.degree(), p) % p


def outside_witness(n, p, expected):
    top = p
    while top * p <= n:
        top *= p
    band = n // top
    x = nmod_poly([0, 1], p)
    short = nmod_poly([pow(j, -1, p) for j in range(1, band + 1)], p)
    one = nmod_poly([1], p)
    critical = (x.pow_mod(n, (x - 1) * short) - 1) // (x - 1)
    assert critical.gcd(short) == one
    unit = complementary_resultant(n, p, one, short)
    assert (band, unit) == expected and character(unit, p) == -1
    print({"degree": n, "outside_prime": p, "band": band,
           "nonresidue_unit": unit}, flush=True)


def actual_control(q, p, generator, exponents, expected_digits,
                   expected_unit, expected_ratio, expected_mismatch):
    assert prime(q) and prime(p) and q % 4 == 3 and p % 4 == 3
    n = q * q
    power_two = 1 << (n.bit_length() - 1)
    assert 6 * power_two < 4 * n < 7 * power_two
    assert (p - 1) % q == 0 and pow(generator, q, p) == 1 and generator != 1
    assert p < n < p * p
    roots = [pow(generator, e, p) for e in exponents]
    labels = [character(e, q) for e in exponents]
    assert labels == [1, -1]
    assert roots[0] * roots[1] % p != 1  # two different inverse pairs

    inverse = inverses(p)
    b = n // p
    x = nmod_poly([0, 1], p)
    short = nmod_poly(inverse[1:b + 1], p)
    contact = (x - roots[0]) * (x - roots[1])
    # This is the COMPLETE contact gcd over all n-th roots, not only
    # a search on the lower q-th-root packet. At x=1, G(1)=n is nonzero.
    critical_remainder = (x.pow_mod(n, short * (x - 1)) - 1) // (x - 1)
    assert critical_remainder.gcd(short) == contact

    digits = [lifted_digit(n, p, r, inverse) for r in roots]
    assert digits == expected_digits and all(digits)
    # Hence both roots have depth 1, every other critical place is a unit,
    # the two quadratic branch depths are (1,1), and v_p(content C)=1.
    content_depth = 1
    regular = complementary_resultant(n, p, contact, short)
    regular = regular * pow(roots[0] * roots[1] % p, -1, p) % p
    unit = regular * digits[0] * digits[1] % p
    assert unit == expected_unit and character(unit, p) == 1

    beta = character(-1, p)
    ratio = character((1 - roots[0]) * (1 - roots[1]), p)
    # Coherent plus-label representatives: the first contact and the
    # inverse of the second, whose exponent is a quadratic residue mod q.
    plus_representatives = [roots[0], pow(roots[1], -1, p)]
    assert character((-exponents[1]) % q, q) == 1
    mismatch = character((1 - plus_representatives[0]) *
                         (1 - plus_representatives[1]), p)
    assert ratio == beta ** content_depth * mismatch
    assert ratio == expected_ratio and mismatch == expected_mismatch
    leftover = short // contact
    rho = character(complementary_resultant(n, p, contact, leftover), p)
    signs = (ratio * rho, rho)
    print({"q": q, "p": p, "complete_contacts": roots,
           "quadratic_labels": labels, "depths": [1, 1],
           "divided_digits": digits, "full_unit": unit,
           "content_depth": content_depth, "beta": beta,
           "mismatch_character": mismatch, "hasse_ratio": ratio,
           "hasse_pair": signs}, flush=True)
    return signs


def main():
    start = monotonic()
    assert actual_control(7307, 102299, 16384, [302, 4477],
                          [33108, 93088], 56322, -1, 1) == (-1, 1)
    assert actual_control(121607, 729643, 64, [58637, 113902],
                          [265461, 489549], 398078, 1, -1) == (1, 1)
    outside_witness(7307 ** 2, 11, (2, 2))
    outside_witness(121607 ** 2, 11, (6, 8))
    print("PASS: same split content parity and beta, opposite actual ratios;",
          round(monotonic() - start, 3), "seconds")


if __name__ == "__main__":
    main()
