#!/usr/bin/env python3
"""Actual harmonic discriminant units without materializing degree n."""
from hashlib import sha256
from math import isqrt, lcm
from random import Random

from flint import nmod_poly
from sympy import Poly, Rational, primerange, symbols


def power_at(n, p):
    e, P = 0, 1
    while P * p <= n:
        e, P = e + 1, P * p
    return e, P


def harmonic(b, p):
    return nmod_poly([0] + [pow(i, -1, p) for i in range(1, b + 1)], p)


def exponent_period(H, p):
    # Including X and X-1 is harmless, but excluding them saves factors.
    _, factors = H.factor()
    x = nmod_poly([0, 1], p)
    f = {h.degree() for h, _ in factors if h != x and h != x - 1}
    return lcm(p, *(p**d - 1 for d in f))


def geom_mod(n, H, p):
    """Compute the full geometric sum, without dividing by X-1."""
    x = nmod_poly([0, 1], p)
    A, B = nmod_poly([1], p), nmod_poly([], p)
    for bit in bin(n)[2:]:
        B, A = (B * (1 + A)) % H, (A * A) % H
        if bit == "1":
            B, A = (B + A) % H, (A * x) % H
    return B


def signed_mod_resultant(H, G, degree_g, p):
    if not G:
        return 0
    r = int(H.resultant(G))
    m = H.degree()
    c = int(H.leading_coefficient())
    return r * pow(c, degree_g - G.degree(), p) * (-1)**(m * (degree_g % 2)) % p


def normalized(n, p):
    e, P = power_at(n, p)
    H = harmonic(n // P, p)
    if e == 0:
        H += 1
    G = geom_mod(n, H, p)
    r = signed_mod_resultant(H, G, n - 1, p)
    u = (-1 if n % 4 in (2, 3) else 1) * n * pow(r, P, p) % p
    return u, H.gcd(G).degree(), H, G


def direct_literal(n, p):
    _, P = power_at(n, p)
    a = [P % p]
    for k in range(1, n + 1):
        k0 = k
        v = 1
        while k0 % p == 0:
            k0 //= p
            v *= p
        a.append((P // v) * pow(k0, -1, p) % p)
    G = nmod_poly([1] * n, p)
    u = int(G.resultant(nmod_poly(a, p))) * n * (-1)**(n*(n-1)//2) % p
    return u, G.gcd(nmod_poly(a, p)).degree()


def longest_cell(K, ps):
    M = 1 << K
    lo, hi = 3*M//2, 7*M//4
    B = {lo, hi}
    for p in ps:
        _, P = power_at(lo, p)
        while P < hi:
            for b in range(1, p):
                z = b*P
                if lo < z < hi:
                    B.add(z)
            P *= p
    B = sorted(B)
    return max(zip(B, B[1:]), key=lambda w: w[1] - w[0])


def choose_root(K, ps):
    lo, hi = longest_cell(K, ps)
    bands = [(p, lo // power_at(lo, p)[1]) for p in ps]
    T = lcm(2, *(exponent_period(harmonic(b, p), p) for p, b in bands))
    s = isqrt(lo) + 1
    s += (1 - s) % T
    if s*s >= hi:
        return
    n = s*s
    for p, b in bands:
        assert n // power_at(n, p)[1] == b
        u, d, H, G = normalized(n, p)
        assert d == 0 and pow(u, (p - 1)//2, p) == 1, (K, p, b, u, d)
        # Separate factor-field checks and exact base-field unit.
        _, factors = H.factor()
        x = nmod_poly([0, 1], p)
        m = next((r for f, r in factors if f == x - 1), 0)
        P = power_at(n, p)[1]
        c = pow(b, -1, p)
        prediction = n * pow(pow(c, n-1, p)*pow(n, m, p) % p, P, p) % p
        assert u == prediction
        for f, _ in factors:
            assert G % f == nmod_poly([n % p if f == x-1 else 1], p)
    witness = None
    for p in primerange(ps[-1] + 1, ps[-1] + 125):
        u, _, _, _ = normalized(n, p)
        if pow(u, (p-1)//2, p) == p-1:
            witness = (p,u)
            break
    digest = sha256(s.to_bytes((s.bit_length() + 7)//8, "big")).hexdigest()
    print(f"K={K}, p_max={ps[-1]}, modulus_bits={T.bit_length()}, "
          f"bands_gt_1={sum(b > 1 for p,b in bands)}, outside={witness}, root_sha256={digest}")
    return s, T


def controls():
    rng = Random(729134)
    cases = [(n,p) for n in (9,25,49,81,121,169) for p in (3,5,7,11,13,19)]
    cases += [(rng.randrange(2, 220), rng.choice((3,5,7,11,13,17,19))) for _ in range(160)]
    for n, p in cases:
        u, _, _, _ = normalized(n, p)
        expect, direct_gcd = direct_literal(n,p)
        assert u == expect, (n,p,u,expect)
        assert (u == 0) == (n % p == 0 or direct_gcd > 0)
    x = symbols("x")
    for n, p in [(9, 7), (25, 3), (49, 5), (49, 19), (81, 13)]:
        f = Poly(1 + sum(Rational(1,k)*x**k for k in range(1,n+1)),x)
        P = power_at(n, p)[1]
        d = Rational(f.discriminant()) * P**(n-1)
        assert int(d.p) * pow(int(d.q), -1, p) % p == normalized(n,p)[0]
    # Explicit factor-wise Frobenius controls independent of the phase n=1.
    total = 0
    for p in [3,5,7,11,13,17,19]:
        x = nmod_poly([0,1], p)
        for b in range(1,p):
            _, factors = harmonic(b,p).factor()
            for h, _ in factors:
                if h in (x, x-1):
                    continue
                for j in range(1,4):
                    n = p**j + (p**h.degree()-1)
                    G = geom_mod(n,h,p)
                    assert G and G == (x-1).pow_mod(p**j-1,h)
                    total += 1
    # Leading band alone is not enough (the familiar prime 19 at degree 49).
    assert pow(normalized(49,19)[0],9,19) == 18
    print(f"{len(cases)} literal reductions; five rational discriminants; {total} Frobenius factors")


if __name__ == "__main__":
    controls()
    for K, bound in [(60, 13),(192, 19),(512, 31),(1024, 41),(2048, 53),
                     (4096, 79),(8192, 113),(32768, 173)]:
        assert choose_root(K, list(primerange(3,bound+1))), (K,bound)
