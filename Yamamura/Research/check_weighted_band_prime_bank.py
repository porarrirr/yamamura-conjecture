#!/usr/bin/env python3
"""Replay exact controls for logarithmically growing small-prime obstructions.

Python 3.12, SymPy 1.14. Proth certificates establish primality of the large
sample roots; SymPy's primality screen is only used to find a candidate.
Neither the analytic AP theorem nor the asymptotic statements are inferred
from this finite replay.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import isqrt, lcm
from time import monotonic

from sympy import Poly, Symbol, isprime, primerange
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_add, gf_mul, gf_rem

X = Symbol("X")


def band(n, p):
    e, power = 0, 1
    while power * p <= n:
        power *= p
        e += 1
    return e, n // power, power


@lru_cache(None)
def kernel(p, b):
    return Poly.from_list([b * pow(j, -1, p) % p for j in range(b, 0, -1)], X, modulus=p)


@lru_cache(None)
def kernel_factors(p, b):
    if b == 1:
        return ()
    fs = kernel(p, b).factor_list()[1]
    prod = Poly(1, X, modulus=p)
    for f, h in fs:
        prod *= f**h
    assert prod == kernel(p, b)
    return tuple(fs)


@lru_cache(None)
def modulus_at(p, b):
    return p * lcm(*(p**f.degree() - 1 for f, _ in kernel_factors(p, b)))


def window(k):
    return 3 * 2**(k - 1), 7 * 2**(k - 2)


def band_cells(k, ps):
    L, U = window(k)
    boundaries = {L, U}
    for p in ps:
        _, b, power = band(L, p)
        while (b + 1) * power < U:
            boundary = (b + 1) * power
            boundaries.add(boundary)
            _, b, power = band(boundary, p)
    xs = sorted(boundaries)
    for lo, hi in zip(xs, xs[1:]):
        assert all(band(lo, p) == band(hi - 1, p) for p in ps)
        yield lo, hi


def proth_prime(lo, hi, residue, m):
    """Pick a proved prime q in the (lo, hi) *degree* interval, q == residue mod odd m."""
    assert m % 2 and lo < hi
    left, right = isqrt(lo) + 1, isqrt(hi - 1)
    if left >= right:
        return None
    F = 1 << ((right.bit_length() + 1) // 2)
    assert F * F > right
    # q = 1 + F * k where k is odd < F.  CRT with the required odd part.
    z = 1 + F
    stride = 2 * F
    first = z + stride * ((residue - z) * pow(stride, -1, m) % m)
    step = stride * m
    count = (right - left) // step
    if count < 32:
        return None
    top = min(right, left + 24000 * step)
    for q in range(first + step * ((left - first + step - 1) // step), top + 1, step):
        if q % m != residue % m or not isprime(q):
            continue
        for a in range(2, 250):
            if pow(a, (q - 1) // 2, q) == q - 1:
                assert 0 < (q - 1) // F < F and (q - 1) % (2 * F) == F
                assert lo < q*q < hi
                return q, F, a
    return None


def geom(base, n, f, p):
    """Independent doubling in F_p[X]/f: (base**n, sum_{i=0}^{n-1}base**i)."""
    x, s = [1], []
    for bit in bin(n)[2:]:
        s = gf_rem(gf_add(s, gf_mul(x, s, p, ZZ), p, ZZ), f, p, ZZ)
        x = gf_rem(gf_mul(x, x, p, ZZ), f, p, ZZ)
        if bit == "1":
            s = gf_add(s, x, p, ZZ)
            x = gf_rem(gf_mul(x, base, p, ZZ), f, p, ZZ)
    return x, s


def cof_residues(q, p):
    # Return the two monic-normalized residues; x and scalar unit removed.
    _, b, _ = band(q*q, p)
    K = kernel(p, b)
    if K.degree() == 0:
        return (1, 1)
    f = [int(c) % p for c in K.all_coeffs()]
    xp, S0 = geom([1, 0], q, f, p)
    _, S1 = geom(xp, q, f, p)
    return tuple(int(K.resultant(Poly.from_list(S, X, modulus=p))) % p for S in (S0, S1))


def exact_direct(q, p):
    """Smaller independent full coefficient calculation; includes nonunits."""
    n = q*q
    e, b, _ = band(n, p)
    A = [0] * (n + 1)
    A[0] = pow(p, e, p)
    for i in range(1, n + 1):
        v, j = 0, i
        while j % p == 0:
            v, j = v + 1, j // p
        A[i] = pow(p, e-v, p) * pow(j, -1, p) % p
    P = Poly.from_list(A[::-1], X, modulus=p)
    fs = ([1] * q, [int(j % q == 0) for j in range(q*(q-1) + 1)])
    expected = cof_residues(q, p)
    for coefs, exp in zip(fs, expected):
        C = Poly.from_list(coefs, X, modulus=p)
        want = pow(exp * pow(b, -C.degree(), p) % p, p**e, p)
        assert int(C.resultant(P)) % p == want, (q, p, b, want)


def local_sample(Y):
    ps = list(primerange(3, Y + 1))
    for k in range(641, 2400, 41):
        choices = []
        for lo, hi in band_cells(k, ps):
            m = lcm(2, *(modulus_at(p, band(lo, p)[1]) for p in ps))
            odd = m // (m & -m)
            room = (isqrt(hi-1) - isqrt(lo)).bit_length()
            choices.append((odd.bit_length() - room, m, odd, lo, hi))
        for _, m, odd, lo, hi in sorted(choices)[:4]:
            proof = proth_prime(lo, hi, 1, odd)
            if proof and proof[0] % m == 1:
                q, F, a = proof
                assert all(cof_residues(q, p) == (1, 1) for p in ps)
                assert all(q % modulus_at(p, band(q*q, p)[1]) == 1 for p in ps)
                return k, q, F.bit_length()-1, a, m.bit_length(), len(ps)
    raise AssertionError(("no explicit Proth anchor at this Y", Y))


def crt_nonresidues(Y):
    a, m = 0, 1
    for p in primerange(3, Y+1):
        b = next(b for b in range(2, p) if pow(b, (p-1)//2, p) == p-1)
        a += m * ((b-a) * pow(m, -1, p) % p)
        m *= p
    return a, m


def parity_sample(Y):
    a, m = crt_nonresidues(Y)
    for k in range(6*m.bit_length(), 6*m.bit_length()+12):
        pr = proth_prime(*window(k), a, m)
        if pr:
            q, F, witness = pr
            assert F >= Y and q > Y and q % 4 == 1
            assert all(pow(p, (q-1)//2, q) == q-1
                       for p in primerange(3, Y+1))
            return k, q, F.bit_length()-1, witness, m.bit_length()
    raise AssertionError(("no explicit parity anchor", Y))


def negative_control():
    # No inertia support does NOT imply the normalized unit is square.
    for q in primerange(11, 2000):
        n = q*q
        lo, hi = window(n.bit_length()-1)
        if not lo < n < hi:
            continue
        tpow = (q-1) & (1-q)
        for p in primerange(7, 40):
            if p == q or tpow <= p-2 or pow(p, (q-1)//2, q) != q-1:
                continue
            r0, r1 = cof_residues(q,p)
            assert r0 and r1
            if pow(r0*r1 % p, (p-1)//2, p) == p-1:
                return q, p, r0, r1
    raise AssertionError("no negative control")


def main():
    ap = ArgumentParser()
    ap.add_argument("--local", type=int, default=31)
    ap.add_argument("--parity", type=int, default=97)
    ns = ap.parse_args()
    start = monotonic()
    count = 0
    for q in (5, 7, 11, 13):
        for p in (3, 5, 7, 11, 13, 17):
            exact_direct(q, p)
            count += 2
    print("full coefficient vs. reversed resultants:", count, flush=True)
    print("unit-sign negative control (q,p,Rq,Rq2):", negative_control(), flush=True)
    local = local_sample(ns.local)
    parity = parity_sample(ns.parity)
    print("local sample (k,q,F exponent,Proth base,modulus bits,odd-prime count):",
          local, flush=True)
    print("parity sample (k,q,F exponent,Proth base,odd CRT bits):",
          parity, flush=True)
    if ns.local == 31 and ns.parity == 97:
        # These witness non-squareness despite the two different escape properties.
        for ans, p, pair in ((local, 41, (5, 35)), (parity, 11, (10, 5))):
            assert cof_residues(ans[1], p) == pair
            assert pow(pair[0]*pair[1] % p, (p-1)//2, p) == p-1
        print("explicit unit witnesses at the two certified roots:", 41, 11, flush=True)
    print("seconds:", round(monotonic()-start, 3))


if __name__ == "__main__":
    main()
