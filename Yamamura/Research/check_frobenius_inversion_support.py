#!/usr/bin/env python3
"""Exact checks of the corrected harmonic third-band cubic translates."""

from itertools import product
from math import gcd, isqrt, prod

from sympy import Poly, isprime, primerange, symbols

X = symbols("x")


class Quadratic:
    """Arithmetic in F_p[alpha], alpha² + (3/2) alpha + 3 = 0."""

    def __init__(self, p):
        self.p = p
        self.c = 3 * pow(2, -1, p) % p

    def mul(self, v, w):
        a, b = v
        c, d = w
        return ((a*c - 3*b*d) % self.p, (a*d + b*c - self.c*b*d) % self.p)

    def power(self, word, exponent):
        acc = (1, 0)
        while exponent:
            if exponent & 1:
                acc = self.mul(acc, word)
            word = self.mul(word, word)
            exponent >>= 1
        return acc

    def norm(self, v):
        a, b = v
        return (a*a - self.c*a*b + 3*b*b) % self.p

    def norm_minus_one(self, t):
        a, b = self.power((0, 1), t)
        return self.norm((a-1, b))

    def bit(self, a):
        euler = pow(a % self.p, (self.p-1)//2, self.p)
        assert euler in (1, self.p-1)
        return int(euler != 1)

    def bits_cd(self, primes, exponents):
        base = prod(q ** (k-1) for q, k in zip(primes, exponents, strict=True))
        terms = [base]
        for q in primes:
            terms += [q*t for t in terms]
        return sum(self.bit(self.norm_minus_one(t)) for t in terms) % 2


def verify_exact_original_resultants(p, field):
    q = p
    count = 0
    for s in range(isqrt(3*q-1)+1, isqrt(4*q-1)+1):
        if s % 2 == 0:
            continue
        n = s*s
        # Use the ORIGINAL coefficients of p F_n; no K substitution here.
        a = Poly.from_list(
            [pow(k//p, -1, p) if k and k % p == 0 else 0
             for k in range(n, -1, -1)], X, modulus=p)
        g = Poly.from_list([1]*n, X, modulus=p)
        r = int(g.resultant(a)) % p
        unit = (field.norm_minus_one(n) * pow(field.norm_minus_one(1), -1, p)) % p
        assert r == pow(pow(3, -1, p), n-1, p) * unit % p, (p, n, r, unit)
        count += 1
    return count


def make_degree(p, modulus, residue, step):
    """Find an exact band-3 strict-Q3 degree n=(step*r)^2."""
    assert isprime(p) and residue % 2 == 1 and modulus % 2 == 0
    for e in range(1, 121):
        b = p**e
        lo, hi = 3*b, 4*b-1
        for k in range(lo.bit_length()-2, hi.bit_length()):
            dyadic = 1 << k
            a = max(lo, (3*dyadic+1)//2)
            z = min(hi, (7*dyadic-1)//4)
            if a > z:
                continue
            r_min = (isqrt(a-1)+step)//step
            r = r_min+(residue-r_min) % modulus
            n = (step*r)**2
            if n <= z:
                assert a <= n <= z
                return n
    raise AssertionError((p, modulus, residue, step))


def main():
    eligible = []
    original = 0
    for p0 in primerange(7, 6000):
        p = int(p0)
        if p % 9 != 1 or pow(13, (p-1)//2, p) != p-1 or pow(3, (p-1)//3, p) == 1:
            continue
        eligible.append(p)
        K = Quadratic(p)
        M = p*p-1
        u = 1+M//3
        v = u*u % M
        w = pow(3, (p-1)//3, p)
        assert pow(K.c*K.c-12, (p-1)//2, p) == p-1
        assert K.power((0, 1), M//3) == (w, 0)
        assert w != 1 and pow(w, 3, p) == 1
        assert v == 1+2*M//3 and pow(u, 3, M) == 1
        Bs = [K.norm_minus_one(z) for z in (1, u, v)]
        assert Bs == [(3*pow(w, 2*j, p)+K.c*pow(w, j, p)+1) % p for j in range(3)]
        assert Bs[1]*Bs[2]*4 % p == 13 % p
        assert K.bit(Bs[1]) ^ K.bit(Bs[2]) == 1
        if p < 400:
            original += verify_exact_original_resultants(p, K)

    controls = {
        19: (1201, 2281, 3001),
        37: (457, 4561, 7297),
        109: (51481, 63361, 87121),
        163: (141697, 221401, 327673),
    }
    for p, qs in controls.items():
        assert p in eligible
        K = Quadratic(p)
        M = p*p-1
        u = 1+M//3
        d = prod(qs)
        assert all(isprime(q) and q % M == u for q in qs)
        n = make_degree(p, p*M*d, 1, d)
        assert gcd(n, p*M) == 1 and n % M == 1
        assert K.bits_cd(qs, (1,1,1)) == 1
        assert sum(K.bits_cd(qs, ks) for ks in product((1,2), repeat=3)) % 2 == 1
        assert K.norm_minus_one(n) == K.norm_minus_one(1)
        n1 = make_degree(p, M, u*u % M, 1)
        n2 = make_degree(p, M, u, 1)
        assert n1 % M == u and n2 % M == u*u % M
        assert K.bit(K.norm_minus_one(n1)) ^ K.bit(K.norm_minus_one(n2)) == 1
    assert (old := Quadratic(19)).c == 11
    assert old.norm_minus_one((4715*4429)**2) * pow(old.norm_minus_one(1), -1, 19) % 19 == 12
    print(f"PASS: {len(eligible)} quadratic sign pairs, {original} original-polynomial "
          f"resultants, {len(controls)} strict-Q3 cancellation controls and witness pairs")


if __name__ == "__main__":
    main()
