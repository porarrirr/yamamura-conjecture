#!/usr/bin/env python3
"""Exact controls for the septimal cut and primitive odd-degree budget.

Requires python-flint 0.9.0 and SymPy 1.14.0. No analytic inputs.
"""
from math import gcd, isqrt, lcm, prod

from flint import fmpz_poly, nmod_poly
from sympy import Poly, Symbol, cyclotomic_poly, n_order, primerange, nextprime

Z = Symbol("z")
INERT = (3, 5, 6)


def geopow(x, n, mod, p):
    """Compute (x^n, 1+...+x^(n-1)) by binary segment concatenation."""
    v, s = nmod_poly([1], p), nmod_poly([], p)
    w, g = x, nmod_poly([1], p)
    while n:
        if n & 1:
            s, v = (s + v*g) % mod, (v*w) % mod
        g, w = (g + w*g) % mod, (w*w) % mod
        n >>= 1
    return v, s


def band(n, p):
    P = 1
    while P * p <= n:
        P *= p
    return P, n // P


def character7(m):
    p = 7
    k = nmod_poly([3, -2, 1], p)
    x = nmod_poly([0, 1], p)
    return int(k.resultant(geopow(x, m, k, p)[1]))


def small_odd_collisions(n, q, B):
    """Check the necessary small-prime condition without computing v_p."""
    suspicious = []
    for p0 in primerange(2, B + 1):
        p = int(p0)
        if p % 7 not in INERT:
            continue
        assert p < q
        _, b = band(n, p)
        K = nmod_poly([pow(j, -1, p) for j in range(1, b+1)], p)
        if K.degree() <= 0:
            continue
        x = nmod_poly([0, 1], p)
        _, S = geopow(x, q*q, K, p)
        G = K.gcd(S)
        if G.degree() > 0 and any(f.degree() % 2 for f, _ in G.factor()[1]):
            suspicious.append(p)
    return suspicious


def direct_result(n, q, p):
    P, _ = band(n, p)
    m = q*q
    fold = [0]*m
    # Scan every index, independent of the small harmonic polynomial.
    for j in range(1, n + 1):
        if j % P == 0:
            fold[j % m] += pow(j // P, -1, p)
    return int(nmod_poly([1]*m, p).resultant(nmod_poly(fold, p)))


def floor_root(n, exponent):
    lo, hi = 0, 1
    while hi**exponent <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**exponent <= n:
            lo = mid
        else:
            hi = mid
    return lo


def aligned_rows(t, count):
    A = 7**(2*t)
    k = max(4, (A**3).bit_length())
    rows = []
    while len(rows) < count:
        X = 2**k
        P = band(X, 7)[0]
        if 2*P < X and 7*X < 16*P:
            q = int(nextprime(isqrt((3*X)//(2*A))))
            while 4*A*q*q < 7*X:
                if q>A and q*q%48 == 25 and q%7 in INERT:
                    n = A*q*q
                    assert 6*X < 4*n and band(n, 7) == (P, 3)
                    if sum(pow(j, -1, q) for j in range(1, A+1)) % q != 0:
                        rows.append((k, q, n))
                        if len(rows) == count:
                            break
                q = int(nextprime(q))
        k += 1
    return rows


def exact_n25():
    n = 25
    L = lcm(*range(1,n+1))
    T = int(fmpz_poly([1]*n).resultant(
        fmpz_poly([L] + [L//j for j in range(1,n+1)])))
    assert T > 0 and T%7 in INERT and T%5
    hits = []
    for p0 in primerange(3, 50_000):
        p = int(p0)
        if p%7 in INERT and T % p == 0:
            u, v = T, 0
            while u % p == 0:
                u //= p
                v += 1
            if v%2:
                assert n_order(p, 25)%2
                hits.append((p, v))
    return hits


def primitive_controls():
    # Cross-check the primitive factor test independently with multiplicative orders.
    P = [int(p) for p in primerange(2, 50) if p%7 in INERT]
    factors = {h: Poly(cyclotomic_poly(h, Z), Z) for h in range(1, 48, 2)}
    U = prod(int(factors[h].eval(p)) for p in P for h in range(1, p-1, 2))
    hits = 0
    for q0 in primerange(51, 3000):
        q = int(q0)
        for p in P:
            h = int(n_order(p, q))
            if h%2 and h <= p-2:
                assert factors[h].eval(p)%q == U%q == 0
                hits += 1
    assert hits > 20
    return hits


def main():
    residues = [q for q in range(48) if gcd(q, 48) == 1]
    assert len(residues) == 16
    expected = [q for q in residues if q*q%48 == 25]
    assert len(expected) == 8
    assert [q for q in residues if character7(q*q) in INERT] == expected
    assert all(character7(q*q) == 3 for q in expected)
    direct = 0
    for t in (0,1):
        for q in (5,13,37):
            n = 7**(2*t)*q*q
            assert band(n, 7)[1] == 3
            assert direct_result(n, q, 7) == character7(q*q) == 3
            direct += 1
    ncases = passed = 0
    for t in (0,1,2):
        for k, q, n in aligned_rows(t, 5):
            ncases += 1
            assert character7(q*q) == 3
            if n <= 300_000:
                assert direct_result(n, q, 7) == 3
                direct += 1
            B = floor_root(3*2**(k-1), 5 if t == 0 else 6)
            if not small_odd_collisions(n, q, B):
                # The nonresidue of the positive retained resultant forces
                # a surviving odd prime greater than the actual block cutoff.
                passed += 1
                print(f"t={t} k={k} q={q} n={n}: cut=3, no odd candidate <= {B}")
    assert passed >= 12 and direct >= 2
    hits = primitive_controls()
    print(f"{ncases} aligned cases ({passed} lower exclusions); "
          f"{direct} independent direct folds; {hits} primitive-order controls")
    assert exact_n25() == []
    print("n=25 exact resultant: negative sector sign, no odd sector valuation below 50000")


if __name__ == "__main__":
    main()
