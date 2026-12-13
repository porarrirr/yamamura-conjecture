"""Check the finite small-cofactor branch of the two-orbit bound.

Standard library by default; --harmonic adds independent finite field controls
with python-flint 0.9.0. No assumption that any companion prime exists.
"""
from collections import Counter
from math import isqrt
import sys


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def short_exponent():
    triples = divisors = 0
    for f in range(3, 41, 2):
        if not prime(f):
            continue
        cap = (9 * (f - 1)) ** 2
        for p in range(2*f + 3, 2 + cap//f, 2):
            if not prime(p):
                continue
            T = (p**f - 1)//(p - 1)
            for c in range(f, min(cap//(p-1), (p+1)//(2*f+2)) + 1):
                triples += 1
                if T % c:
                    continue
                divisors += 1
                n = T//c
                if isqrt(n)**2 == n:
                    raise AssertionError((p, f, c, n))
    print("short exponent: triples, divisors, squares:", triples, divisors, 0)
    assert (triples, divisors) == (2095, 60)


def harmonic(cap=251):
    from flint import nmod_poly
    primes = bands = orbits = 0
    for p in range(5, cap+1, 2):
        if not prime(p):
            continue
        primes += 1
        coeffs = []
        for b in range(1, p):
            coeffs.append(pow(b, -1, p))
            if b < 8:
                continue
            bands += 1
            F = nmod_poly(coeffs, p)
            lead, factors = F.factor()
            product = nmod_poly([int(lead)], p)
            counts = Counter()
            for g, e in factors:
                product *= g**e
                f = g.degree()
                # Monic irreducible of odd degree f has norm-one roots iff
                # its constant coefficient is -1. Ignore multiplicities.
                if f >= 3 and f % 2 and int(g[0]) == p-1:
                    counts[f] += 1
            if product != F:
                raise AssertionError(("recomposition", p, b))
            if any(v > 1 for v in counts.values()):
                raise AssertionError(("two orbits", p, b, counts))
            orbits += sum(counts.values())
    print("harmonic: primes, bands, norm-one factors, same-degree pairs:",
          primes, bands, orbits, 0)
    assert (primes, bands, orbits) == (52, 5664, 44)


if __name__ == "__main__":
    short_exponent()
    if "--harmonic" in sys.argv:
        harmonic()

