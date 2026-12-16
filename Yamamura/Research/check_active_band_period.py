"""Exact eight-root control for the common period and the independent probe signs.

The cyclotomic column check uses geometric sums in finite polynomial quotient
rings. The interval and every prime-power window use integer arithmetic.
"""

from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod
from platform import python_version

import sympy
from sympy import Poly, Symbol, cyclotomic_poly, factorint

X = Symbol("X")
LOW = isqrt(6 << 130) + 1
HIGH = LOW + LOW // 150
ALL_CUTOFF = 13
THREE_CUTOFF = 127
PROBES = (157, 293)
COMMON_NEGATIVE = 3911
FIXTURES = {
    (-1, -1): ((90370220792604096961,), (9516386881, 9517052161)),
    (-1, 1): ((90370220792604207841,), (9516719521, 9517052161)),
    (1, -1): ((90370220792597998561,), (9514280161, 9516719521)),
    (1, 1): ((90370220792605205761,), (9516497761, 9516719521)),
}


@cache
def certify_prime(q):
    """Lucas's full-order primality test with recursive checks on q-1."""
    if q == 2:
        return
    factors = factorint(q - 1)
    assert prod(r**a for r, a in factors.items()) == q - 1
    for r in factors:
        certify_prime(int(r))
    witness = next(
        a for a in range(2, q) if pow(a, q - 1, q) == 1
        and all(gcd(pow(a, (q - 1) // r, q) - 1, q) == 1 for r in factors)
    )
    assert 1 < witness < q


def primes_through(limit):
    return [p for p in range(3, limit + 1, 2)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def leading_digit(n, p):
    power = 1
    while power * p <= n:
        power *= p
    return power, n // power


@cache
def harmonic(p, h):
    return Poly(sum(pow(a, -1, p) * X**a for a in range(1, h + 1)), X, modulus=p)


def active_digits(p):
    """All b with bp^e ≤ n < (b+1)p^e for a real n in [LOW²,HIGH²]."""
    found = set()
    power = p
    while power <= HIGH**2:
        for b in range(1, p):
            if b * power <= HIGH**2 and (b + 1) * power > LOW**2:
                found.add(b)
        power *= p
    return found


def compressed_period():
    period = 2 * 3 * 11
    for p in primes_through(THREE_CUTOFF):
        active = active_digits(p)
        if p <= ALL_CUTOFF:
            for b in active:
                f = harmonic(p, b)
                if not f.eval(1):
                    period = lcm(period, p)
                for g, _ in f.factor_list()[1]:
                    if g.eval(0):
                        period = lcm(period, p**g.degree() - 1)
        elif active & {2, 3}:
            period = lcm(period, p * p - 1)
    return period


def geom_resultant(f, p, d):
    """Evaluate Res(G_d,f) through its remainder and the true leading degree."""
    x = Poly(X, X, modulus=p)
    z = Poly(1, X, modulus=p)
    total = Poly(0, X, modulus=p)
    for bit in format(d, 'b'):
        total = (total * (1 + z)).rem(f)
        z = (z * z).rem(f)
        if bit == '1':
            total = (total + z).rem(f)
            z = (z * x).rem(f)
    # d is odd, so the reversal from G_d,f to f,G_d has even sign.
    return pow(int(f.LC()), d - 1, p) * int(f.monic().resultant(total)) % p


def check_columns(factors, period):
    assert len(set(factors)) == len(factors)
    for q in factors:
        certify_prime(q)
        assert q % period == 1 and q > THREE_CUTOFF
    m = prod(factors)
    n = m**2
    assert LOW <= m <= HIGH and 6 << 130 < n < 7 << 130
    indices = list(product(range(3), repeat=len(factors)))
    divisors = {idx: prod(q**a for q, a in zip(factors, idx)) for idx in indices}
    rows = cells = 0
    for p in primes_through(THREE_CUTOFF):
        _, b = leading_digit(n, p)
        if p > ALL_CUTOFF and b > 3:
            continue
        f = harmonic(p, b)
        packets = {}
        for idx in indices[1:]:
            d = divisors[idx]
            prefixes = geom_resultant(f, p, d)
            factors_below = [v for smaller, v in packets.items()
                             if all(a <= b for a, b in zip(smaller, idx))]
            value = prefixes * pow(prod(factors_below), -1, p) % p
            phi = prod((q - 1) * q**(a - 1) for q, a in zip(factors, idx) if a)
            assert value == pow(int(f.LC()), phi, p)
            assert pow(value, (p - 1) // 2, p) == 1
            packets[idx] = value
            cells += 1
        rows += 1
    return rows, cells


def strict_sign(m, p):
    _, b = leading_digit(m * m, p)
    assert b == 2
    a = 3 * (pow(2, m*m, p) + 1) % p
    value = pow(a, (p - 1) // 2, p)
    assert value in {1, p - 1}
    return 1 if value == 1 else -1


def check_direct():
    """Independent raw cyclotomic resultants over integers for small degrees."""
    count = 0
    for p in (3, 5, 7, 11, 13, 19):
        for b in range(1, min(p, 5)):
            f = harmonic(p, b)
            for q in (7, 11, 13):
                v = geom_resultant(f, p, q)
                phi = Poly(cyclotomic_poly(q, X), X, modulus=p)
                assert v == int(phi.resultant(f)) % p
                count += 1
    # Compare the unit calculation at 2 with the integer polynomial of
    # surviving coefficients in a strict third-quarter degree.
    dyadic = Poly(4*X + 2*X**2 + 4*X**3 + X**4 + 4*X**5 + 6*X**6, X)
    for d in (7, 11, 49, 77, 121, 539):
        phi = Poly(cyclotomic_poly(d, X), X)
        assert int(phi.resultant(dyadic)) % 8 == 1
    return count


def main():
    for p in (*PROBES, COMMON_NEGATIVE):
        certify_prime(p)
    period = compressed_period()
    assert period == 110880
    rows = cells = 0
    for signs, samples in FIXTURES.items():
        for factors in samples:
            r, c = check_columns(factors, period)
            rows += r
            cells += c
            assert tuple(strict_sign(prod(factors), p) for p in PROBES) == signs
            assert strict_sign(prod(factors), COMMON_NEGATIVE) == -1
    print(f"Python {python_version()}, SymPy {sympy.__version__}")
    print(f"period {period}, 4 prime and 4 semiprime roots, {rows} local rows, {cells} packet values")
    print(f"four joint signs in each family at {PROBES}, common negative at {COMMON_NEGATIVE}, {check_direct()} direct odd-prime controls, 6 dyadic controls")


if __name__ == "__main__":
    main()
