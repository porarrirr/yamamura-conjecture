"""Integer checks for the loss bound and its use in a conductor projection."""

from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod


def divisors(n):
    return [a for a in range(1, n + 1) if n % a == 0]


def odd(n):
    return n // (n & -n)


def check_losses():
    primes = (3, 5, 7, 11, 13, 17, 19, 29, 31)
    x = 256
    harmonic = sum(Fraction(1, u) for u in range(1, x + 1))
    inputs = losses = 0
    best = Fraction(0)
    for orders in product(*(divisors(odd(r - 1)) for r in primes)):
        inputs += 1
        g = lcm(*orders)
        total = 0
        weights = {}
        for u in range(1, x + 1):
            kept = lcm(*(a for r, a in zip(primes, orders) if u % r))
            b = g // kept
            w = prod(r for r, a in zip(primes, orders) if kept % a)
            assert u % w == 0 and b <= w and weights.setdefault(b, w) == w
            losses += b > 1
            total += Fraction(b, u)
        assert total <= len(weights) * harmonic
        best = max(best, total / harmonic)
    print("local tuples, nontrivial losses, max ratio", inputs, losses, float(best))


def check_projection():
    # Enumerate every possible local order at r^(2a), with every lift depth.
    factors = ((3, 2), (5, 1), (7, 1), (11, 1), (13, 1))
    n = prod(r ** (2 * a) for r, a in factors)
    choices = [[(f, j) for f in divisors(r - 1) for j in range(1, 2 * a + 1)]
               for r, a in factors]
    cases = strict = even = 0
    for exps in product(*(range(2 * a + 1) for r, a in factors)):
        d = prod(r**b for (r, _), b in zip(factors, exps))
        if d == 1 or n // d > 10000:
            continue
        u = prod(r for (r, _), b in zip(factors, exps) if not b)
        allowed = [[(f, j) for f, j in pairs if not b or f % 2]
                   for b, pairs in zip(exps, choices)]
        for data in product(*allowed):
            g = lcm(*(f for f, _ in data))
            kept = lcm(*(f for (f, _), b in zip(data, exps) if b))
            full = lcm(*(f * r ** (2*a-j) for (f, j), (r, a) in zip(data, factors)))
            lower = lcm(*(f * r ** max(b-j, 0)
                          for (f, j), (r, _), b in zip(data, factors, exps) if b))
            assert lower % 2 == 1 and full % lower == 0
            assert (n // d // u * (g // kept)) % (full // lower) == 0
            assert u >= odd(g) // kept
            cases += 1
            strict += g // kept < u
            even += g % 2 == 0
    print("projections, strict improvements, even full orders", cases, strict, even)


if __name__ == "__main__":
    check_losses()
    check_projection()
