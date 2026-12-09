"""Exact controls for the bounded quotient obstruction (not a degree search)."""
from fractions import Fraction
from math import gcd, isqrt, lcm


def primes():
    seen = []
    for v in range(2, 10**7):
        if all(v % p for p in seen if p*p <= v):
            seen.append(v)
            yield v


def crt(a, M, b, p):
    assert gcd(M, p) == 1
    return (a + M*((b-a)*pow(M, -1, p) % p)) % (M*p), M*p


def construct(shifts, D, K):
    # P(n)=n+c; duplicate ratios k/d give the same rational function.
    ratios = sorted({Fraction(k, d) for k in range(1, K+1)
                     for d in range(1, D+1)})
    forms = [(c, z.numerator, z.denominator) for c in shifts for z in ratios]
    a, M, certs = 1, 2, []
    ps = primes()
    for c, k, d in forms:
        pair = []
        while len(pair) < 2:
            p = next(ps)
            if M % p == 0 or d % p == 0 or k % p == 0:
                continue
            root = next((t for t in range(p)
                         if (d+k*(t*t+c)) % p == 0), None)
            if root is None:
                continue
            a, M = crt(a, M, root, p)
            pair.append(p)
        certs.append((c, k, d, *pair))
    return a, M, certs


def hard_square(a, M, S):
    # Exact interval intersection: strict third dyadic quarter and
    # first leading band at each odd p in S. No floating point.
    for e in range(2*M.bit_length(), 2*M.bit_length()+10000):
        q = 1 << e
        lo, hi = 3*q//2+1, 7*q//4-1
        for p in S:
            u = 1
            while u*p <= hi:
                u *= p
            lo, hi = max(lo, u), min(hi, 2*u-1)
            if lo > hi:
                break
        if lo > hi:
            continue
        L = isqrt(lo-1)+1
        s = L+(a-L) % M
        if s*s <= hi:
            return s, e
    raise RuntimeError('search limit reached (not a proof of recurrence)')


def check(shifts, D, K, S):
    a, M, certs = construct(shifts, D, K)
    s, e = hard_square(a, M, S)
    n = s*s
    assert s % 2 and s % M == a and 3*(1 << e) < 2*n < 7*(1 << (e-1))
    for p in S:
        q = 1
        while q*p <= n:
            q *= p
        assert q <= n < 2*q
    integral = 0
    for c, k, d, p, q in certs:
        v = d+k*(n+c)
        assert p != q and gcd(p*q, d) == 1 and v % (p*q) == 0
        if v % d == 0:
            integral += 1
            assert (v//d) % (p*q) == 0
    print(f'shifts={len(shifts)} D={D} K={K} forms={len(certs)} '
          f'integral={integral} modulus_bits={M.bit_length()} '
          f'root_bits={s.bit_length()} degree_bits={n.bit_length()} '
          f'dyadic_e={e} fixed_primes={S} max_aux={max(max(c[-2:]) for c in certs)}')


if __name__ == '__main__':
    check(range(-2, 3), 3, 3, [3, 5, 7])
    check(range(-4, 5), 5, 5, [3, 5, 7, 11])
