"""Replay the order-filtered Band-3 extraction using the standard library.

The examples test signs of the actual coefficient-dependent resultant.
They are not asserted to be residual roots or an exhaustion of roots.
"""

from functools import cache
from math import gcd, isqrt, lcm, prod


def prime(n):
    if n % 2 == 0:
        return n == 2
    return n > 1 and all(n % j for j in range(3, isqrt(n) + 1, 2))


def q3(n):
    return n // (1 << (n.bit_length() - 3)) == 6


def power_coeffs(n, p):
    """A^n in F_p[A]/(A^2+3A+12), represented as c + d A."""
    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c - 12*b*d) % p, (a*d + b*c - 3*b*d) % p)

    acc, base = (1, 0), (0, 1)
    while n:
        if n % 2:
            acc = mul(acc, base)
        n //= 2
        base = mul(base, base)
    return acc


def resultant(n, p):
    c, d = power_coeffs(n, p)
    return (pow(6, n, p) + pow(2, n, p) - 2*c + 3*d)*pow(11, -1, p) % p


def sign(x, p):
    r = pow(x, p // 2, p)
    assert r in (0, 1, p-1)
    return -1 if r == p-1 else r


def norm_seed(n, p):
    return 11*(4*pow(3, n//2 + 1, p) + 3) % p


def inert_class(v):
    # Fundamental discriminant -39 = -3 * 13.
    return (pow(v, 1, 3), pow(v, 6, 13)) in ((1, 12), (2, 1))


@cache
def phi3(d):
    return (3**d - 1) // prod(phi3(j) for j in range(1, d) if d % j == 0)


def extract(m, d):
    n = m*m
    assert d > 1 and n % d == 0 and n//3 < (2*d+1)**2
    buckets = {}
    for r in range(1, n//(6*d) + 1):
        u = 1 + 2*d*r
        if u > 13 and 3*u <= n < 4*u and inert_class(u):
            buckets.setdefault(r & -r, []).append(r)
    candidates = negative = 1
    for rs in buckets.values():
        D = gcd(phi3(d), prod(1+2*d*r for r in rs))
        if D == 1:
            continue
        lam = lcm(*rs)
        assert all(lam % r == 0 and (lam//r) % 2 == 1 for r in rs)
        T = norm_seed(d, D)
        B = gcd(D, pow(T, d*lam, D)+1)
        candidates *= D
        negative *= B // gcd(B, resultant(n, B))
    return candidates, negative


def trial(m, d):
    n = m*m
    ps, ns = [], []
    for r in range(1, n//(6*d)+1):
        p = 1+2*d*r
        if not (p > 13 and 3*p <= n < 4*p and prime(p)):
            continue
        if sign(-39, p) != -1 or pow(3, d, p) != 1:
            continue
        if any(pow(3, j, p) == 1 for j in range(1, d) if d % j == 0):
            continue
        ps.append(p)
        v = sign(resultant(n, p), p)
        assert v == 0 or v == sign(norm_seed(n, p), p)
        if v == -1:
            ns.append(p)
    return prod(ps), prod(ns)


def main():
    controls = [
        (137, 137, 4933, 1), (197, 197, 9851, 9851),
        (449, 449, 1, 1), (463, 463, 1, 1),
        (1289, 1289, 525913, 525913), (1303, 1303, 437809, 1),
        (117, 81, 3889, 3889), (897, 529, 259211, 259211),
        (1881, 627, 930469, 930469), (1785, 867, 960637, 960637),
        (10065, 3025, 26934601, 26934601),
        (3591, 3249, 3586897, 3586897), (2583, 3321, 1979317, 1979317),
    ]
    for m, d, a, b in controls:
        assert extract(m, d) == trial(m, d) == (a, b)
    print("order extraction and direct enumeration:", len(controls), "controls")
    m, p = 524385, 541
    n = m*m
    assert prime(p) and 3*p**4 <= n < 4*p**4
    assert sign(-39, p) == -1 and pow(3, n, p) == 1
    assert sign(norm_seed(n, p), p) == -1 and resultant(n, p) == 0
    assert power_coeffs(n, p) == (pow(2, n, p), 0)
    print("actual higher-power negative candidate with zero:", m, p)
    q, r, p = 58118941, 7364633, 856049341627307
    n = q*q
    assert prime(q) and q3(n)
    assert p == 1 + 2*q*r and 3*p <= n < 4*p
    # Independent primality checks: trial division, and the order argument
    # certified by third_prime_of_power in Band3InertCertificate.lean.
    assert prime(p) and pow(3, q, p) == 1
    assert sign(-39, p) == -1 and gcd(n, p+1) == 1
    assert norm_seed(n, p) == 698316808491652
    assert sign(norm_seed(n, p), p) == -1
    assert resultant(n, p) == 310287205478742
    assert sign(resultant(n, p), p) == -1
    assert 2*149**7 <= n < 3*149**7
    assert 3*(pow(2, n, 149)+1) % 149 == 52 and sign(52, 149) == -1
    print("strict Q3, third-band negative and NOT residual:", q, p)


if __name__ == "__main__":
    main()
