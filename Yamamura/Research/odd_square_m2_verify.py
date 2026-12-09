#!/usr/bin/env python3
"""
Verification script for research/strategies/odd-square-density-one.md.

Checks:
1. Exact Band m=2 congruence Res(G_n, p^e F_n) == (2^n + 1) / (3 * 2^{n-1}) mod p
   for e = 1, 2, 3 against direct GF(p)[X] resultants.
2. Weil bound on |B_ell cap (u H)| for concrete primes p with ell * Q | ord_p(2).
3. Exhaustive Band m=2 (e=1) witness certification for all odd squares
   n = s^2 with 7 <= s <= 10001 (4,998 squares; combined with 9 and 25,
   all 5,000 odd squares 1 < s^2 <= 100,020,001).
"""

import sys
import time
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import GF


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mult_order(a: int, p: int) -> int:
    phi = p - 1
    for d in sorted(sp.divisors(phi)):
        if pow(a, d, p) == 1:
            return int(d)
    return phi


def direct_res_mod_p(n: int, p: int, e: int) -> int:
    pe = p ** e
    coeffs = [0] * (n + 1)
    coeffs[0] = pe % p
    for k in range(1, n + 1):
        v = 0
        kk = k
        while kk % p == 0:
            kk //= p
            v += 1
        if v == e:
            coeffs[k] = pow(kk, -1, p)
        elif v > e:
            raise ValueError(f"v_p({k}) = {v} > e = {e}")
    R, X = ring("X", GF(p))
    G = sum(X ** j for j in range(n))
    A = sum(coeffs[k] * X ** k for k in range(n + 1))
    return int(G.resultant(A.rem(G))) % p


def verify_band_m2() -> None:
    cases = [
        (13, 5, 1),
        (17, 7, 1),
        (53, 5, 2),
        (61, 5, 2),
        (101, 7, 2),
        (121, 7, 2),
        (257, 5, 3),
    ]
    for n, p, e in cases:
        assert 2 * (p ** e) <= n < 3 * (p ** e)
        direct = direct_res_mod_p(n, p, e)
        pred = ((pow(2, n, p) + 1) * pow(3 * pow(2, n - 1, p), -1, p)) % p
        assert direct == pred, f"Mismatch at n={n}, p={p}, e={e}: {direct} != {pred}"
    print(f"[OK] Band m=2 formula verified against direct GF(p) resultants ({len(cases)}/{len(cases)} cases, e=1,2,3).")


def verify_weil_bound() -> None:
    checked = 0
    for p in [67, 139, 211, 331, 463, 607]:
        q = mult_order(2, p)
        fac = sp.factorint(q)
        odd_primes = sorted(r for r in fac if r >= 3)
        if len(odd_primes) < 2:
            continue
        ell, Q = odd_primes[0], odd_primes[-1]
        if fac[ell] != 1 or fac[Q] != 1:
            continue
        g = pow(2, q // ell, p)
        h = pow(2, q // Q, p)
        H = [pow(h, j, p) for j in range(Q)]
        sq_mod_ell = sorted(set((t * t) % ell for t in range(ell)))
        d_ell = len(sq_mod_ell)
        bad = sum(
            1
            for c in H
            if all(legendre(3 * (c * pow(g, v, p) + 1), p) != -1 for v in sq_mod_ell)
        )
        bound = Q / (2 ** d_ell) + d_ell * (p ** 0.5 + 1) + 1
        assert bad <= bound, f"Weil bound violated at p={p}: {bad} > {bound}"
        checked += 1
    print(f"[OK] Weil coset bound verified for {checked} primes.")


def certify_odd_squares(max_s: int = 10001) -> None:
    t0 = time.time()
    count = 0
    max_steps = (0, 0, 0)
    for s in range(7, max_s + 1, 2):
        n = s * s
        count += 1
        p = int(sp.prevprime(n // 2 + 1))
        steps = 1
        found = False
        while p > n // 3 and p > 3:
            val = (3 * (pow(2, n, p) + 1)) % p
            if val != 0 and legendre(val, p) == -1:
                found = True
                break
            p = int(sp.prevprime(p))
            steps += 1
        assert found, f"No Band m=2 witness found for n={n} (s={s})"
        if steps > max_steps[0]:
            max_steps = (steps, n, p)
    dt = time.time() - t0
    print(
        f"[OK] Certified all {count} odd squares 7^2 <= s^2 <= {max_s}^2 = {max_s**2} "
        f"in {dt:.2f}s (max primes tested: {max_steps[0]} at n={max_steps[1]}, p={max_steps[2]})."
    )


if __name__ == "__main__":
    max_s = int(sys.argv[1]) if len(sys.argv) > 1 else 10001
    verify_band_m2()
    verify_weil_bound()
    certify_odd_squares(max_s)
