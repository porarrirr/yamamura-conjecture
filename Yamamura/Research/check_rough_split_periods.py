"""Exact checks for rough-split-periods.md. Standard library, no prime tables."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt


def factors(n):
    assert n >= 1
    for r in range(2, isqrt(n) + 1):
        if n % r == 0:
            yield r
            while n % r == 0:
                n //= r
        if r * r > n:
            break
    if n > 1:
        yield n


def prime(n):
    return n > 1 and next(factors(n)) == n


def symbol(a, p):
    u = pow(a, (p - 1) // 2, p)
    assert u in (0, 1, p - 1)
    return -1 if u == p - 1 else u


def constants():
    # asinh(x) >= x - x^3/6, by integrating (1+u^2)^(-1/2) >= 1-u^2/2.
    sigma, rho2, rho1 = Q(301, 100), Q(41, 100), Q(49, 100)
    a = rho2 * sigma - 1
    assert 0 < a < 1 and a * (1 - a / 6) ** 2 / rho2 > Q(72, 100) ** 2
    # The integrand decreases until its zero: log(y) < (1+y)/y
    # for 1 <= y <= 2.01. Extend the last positive left rectangle.
    width = Q(58, 3200)
    assert (31 * width) ** 2 < 1 - 2 / sigma < (32 * width) ** 2
    upper = Q(0)
    for i in range(32):
        x = i * width
        y = sigma * (1 - x * x) - 1
        u = (y - 1) / (y + 1)
        assert 0 < u < 1
        upper += width * (2 * u + 2 * u**3 / (3 * (1 - u**2))) / (1 - x*x)
    assert upper / rho1 < Q(652, 1000)
    print("sieve constant gap > 0.068")


def examples():
    for t, m, p, v, y in [(3, 87768731, 7877, 1969, 7869),
                           (-3, 58816621, 6449, 403, 5643)]:
        assert prime(m) == (t == 3) and prime(p)
        assert v == (p - 1) // (4 if t == 3 else 16)
        assert len(list(factors(v))) == 2
        assert all(v % (q*q) and symbol(t, q) == 1 for q in factors(v))
        assert (m*m - t) % v == 0 and m % 2 and m % 3
        assert (m*m) >> ((m*m).bit_length() - 3) == 6
        for i in range(6):
            n = (m * p**i)**2
            power = p**(4 + 2*i)
            assert 2 * power <= n < 3 * power
            assert pow(2, n, p) == y and symbol(3 * (1 + y), p) == -1
        print("tower", t, m, list(factors(m)), "v", list(factors(v)), "six levels")


def residue_checks():
    # Every odd shift and every even shift included in §1 in [-60,60].
    # Test the sign identity for *all* p up to 30000 meeting the short
    # congruences. Additionally find examples with prime-by-prime splitting.
    ps = [p for p in range(5, 30001, 2) if p % 3 == 2 and prime(p)]
    total, covered, branches = 0, {}, Counter()
    for t in range(-60, 61):
        if t in (0, 1) or any(t == -12*i*i for i in range(1, 4)):
            continue
        is_square = t > 0 and isqrt(t)**2 == t
        negative_square = t < 0 and isqrt(-t)**2 == -t
        character = 3 if is_square else t
        if t == -1 or (not t % 2 and negative_square):
            h, mod4 = 2, 1
        elif not t % 2:
            h, mod4 = 2, 3
        else:
            h, mod4 = (16 if t == -3 else 4), 1
        hits = 0
        for p in ps:
            v, rem = divmod(p - 1, h)
            if rem or v % 4 != mod4 or v <= 1:
                continue
            if abs(t) == 3 and p % 7 not in (2, 4):
                continue
            # Unique n mod 8v with n=1 mod 8 and n=t mod v. Compute
            # the sign on this residue independently of the shift formula.
            n = 1 + 8 * (((t - 1) * pow(8, -1, v)) % v)
            assert n % 8 == 1 and (n - t) % v == 0
            y = pow(2, n, p)
            if h == 16:
                z = (8 * y) % p
                assert z in (1, p - 1)
                assert symbol(3*(1+y), p) == -1
                branches[1 if z == 1 else -1] += 1
            else:
                sign = (1 if t % 4 == 1 else -1) if h == 4 else (
                    -1 if t % 2 == 0 and mod4 == 1 else 1)
                assert y == sign * pow(2, t, p) % p
            total += 1
            if symbol(3*(1+y), p) != -1:
                continue
            if all(q >= 5 and v % (q*q) and symbol(character, q) == 1
                   and symbol(t, q) == 1 for q in factors(v)):
                hits += 1
        assert hits, t
        covered[t] = hits
    assert min(branches[1], branches[-1]) > 0
    print("shifts", len(covered), "sign checks", total, "split pairs", sum(covered.values()))
    print("both fourth-power signs", dict(branches))


def sharpness():
    # Test the obstruction including repeated prime factors. For each odd
    # v, having a root of m² = -3 at every prime power (3 excluded) is
    # equivalent to the stated tests by Hensel lifting and CRT.
    count = Counter()
    for v in range(1, 10001, 2):
        if gcd(v, 3) != 1 or not all(symbol(-3, q) == 1 for q in factors(v)):
            continue
        assert v % 3 == 1
        for h in (2, 4, 8):
            p = h * v + 1
            if p < 5 or not prime(p):
                continue
            assert h == 4
            n = 1 + 8 * ((-4 * pow(8, -1, v)) % v)
            assert symbol(3 * (1 + pow(2, n, p)), p) == 1
            count["squarefull factor" if any(v % (q*q) == 0 for q in factors(v))
                  else "squarefree"] += 1
    assert len(count) == 2
    print("smaller 2-parts", dict(count))


if __name__ == "__main__":
    constants()
    examples()
    residue_checks()
    sharpness()
