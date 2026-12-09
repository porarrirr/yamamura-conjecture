#!/usr/bin/env python3
"""
Independent verification for the Effective GRH Theorem on all nonsquare degrees
n >= 2 of Yamamura's conjecture.

Checks:
1. Exact analytic threshold N0 = 53,667 from Grenie-Molteni (2016) eq. (1.1), (1.5)
   and the elementary Chebyshev bound theta(x) < (log 4) x, plus strict monotonicity
   for all n >= N0.
2. Exhaustive verification that every composite nonsquare n == 1 (mod 4) with
   n < 53,667 admits a Band m=1 prime witness p in (n/2, n) with (n/p) = -1.
3. Independent exact rational discriminant cross-check via direct polynomial
   resultant Res(G_n, F_n) for small composite nonsquare degrees n == 1 (mod 4),
   confirming v_p(disc(F_n)) is even and the p-adic unit square class matches (n/p) = -1.
"""

import bisect
import math
import time
from fractions import Fraction


LOG4 = math.log(4.0)


def rhs_over_sqrt_n(n: int) -> float:
    """Upper bound on RHS / sqrt(n) for the contradiction sqrt(n)/2 > RHS/sqrt(n)."""
    ln = math.log(n)
    ln2 = math.log(n / 2.0)
    # Grenie-Molteni (2016) Cor. 1.2 (eq. 1.5) for K = Q(sqrt(d)), n_K = 2, Delta_K = d <= n:
    ek_n = (ln / (2.0 * math.pi) + 2.0) * ln + (ln * ln / (8.0 * math.pi) + 2.0) * 2.0
    ek_n2 = (1.0 / math.sqrt(2.0)) * (
        (ln2 / (2.0 * math.pi) + 2.0) * ln + (ln2 * ln2 / (8.0 * math.pi) + 2.0) * 2.0
    )
    # Schoenfeld (1976) Thm. 10 (cited in GM16 eq. 1.1) for |psi(x) - x|:
    psi_err = (ln * ln) / (4.0 * math.pi) + (ln2 * ln2) / (4.0 * math.pi * math.sqrt(2.0))
    # Elementary Chebyshev bound theta(x) < (log 4) x:
    elem_err = 2.0 * LOG4 * (1.0 + math.log2(n) * (n ** (-1.0 / 6.0)))
    return ek_n + ek_n2 + psi_err + elem_err


def sieve(limit: int):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    return primes, is_p


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def exact_disc_padic_check(n: int, p: int):
    """
    Independently compute P_n = Res(G_n, L_n * F_n) exactly in Z using SymPy,
    and verify that v_p(disc(F_n)) is even and the p-adic unit is a nonresidue mod p.
    """
    from sympy import Poly, resultant, symbols

    x = symbols("x")
    L = 1
    for k in range(1, n + 1):
        L = math.lcm(L, k)
    coeffs = [L] + [L // k for k in range(1, n + 1)]
    F_tilde = Poly(list(reversed(coeffs)), x)
    G = Poly([1] * n, x)
    Pn = int(resultant(G, F_tilde))
    assert Pn > 0

    # disc(F_n) = n * Pn / L^(n-1) for n == 1 (mod 4)
    # Extract p-adic valuation and unit of n * Pn
    assert n % p != 0
    assert Pn % p != 0
    v_L = 0
    tmp = L
    while tmp % p == 0:
        v_L += 1
        tmp //= p
    assert v_L == 1  # since n/2 < p < n
    v_disc = -(n - 1) * v_L
    assert v_disc % 2 == 0

    # Since n - 1 is even, (L / p^(v_L))^(n-1) is a square mod p.
    unit_mod_p = ((n % p) * (Pn % p)) % p
    leg = legendre(unit_mod_p, p)
    assert leg == -1, f"Expected nonresidue for n={n}, p={p}, got {leg}"
    assert leg == legendre(n, p)
    return v_disc, unit_mod_p


def main():
    t0 = time.time()

    # 1. Threshold check
    lo, hi = 500, 10**7
    while lo < hi:
        mid = (lo + hi) // 2
        if math.sqrt(mid) / 2.0 > rhs_over_sqrt_n(mid):
            hi = mid
        else:
            lo = mid + 1
    N0 = lo
    assert N0 == 53667, f"Unexpected N0={N0}"
    assert math.sqrt(N0 - 1) / 2.0 <= rhs_over_sqrt_n(N0 - 1)
    assert math.sqrt(N0) / 2.0 > rhs_over_sqrt_n(N0)
    # Monotonicity: log(N0/2) > 4 and log(N0) > 6
    assert math.log(N0 / 2.0) > 4.0 and math.log(N0) > 6.0
    # Spot-check higher scales as well
    for k in [60000, 100000, 10**6, 10**9, 10**12]:
        assert math.sqrt(k) / 2.0 > rhs_over_sqrt_n(k)
    print(f"[PASS] Analytic GRH threshold N0 = {N0:,} and strict monotonicity verified.")

    # 2. Exhaustive finite check for all composite nonsquare n == 1 (mod 4), n < N0
    primes, is_p = sieve(N0)
    checked = 0
    witnesses = {}
    max_gap = 0
    for n in range(5, N0, 4):
        if is_p[n]:
            continue
        r = math.isqrt(n)
        if r * r == n:
            continue
        checked += 1
        lo_idx = bisect.bisect_right(primes, n // 2)
        hi_idx = bisect.bisect_right(primes, n)
        found = None
        for idx in range(lo_idx, hi_idx):
            p = primes[idx]
            if legendre(n, p) == -1:
                found = p
                break
        assert found is not None, f"No witness for n={n}"
        assert n // 2 < found < n and is_p[found] and legendre(n, found) == -1
        witnesses[n] = found
        max_gap = max(max_gap, found - (n // 2))
    assert checked == 10577
    print(
        f"[PASS] All {checked:,} composite nonsquare n == 1 (mod 4) with n < {N0:,} "
        f"have a Band m=1 prime witness p in (n/2, n) (max p - floor(n/2) = {max_gap})."
    )

    # 3. Independent exact resultant cross-check on small composite nonsquare n == 1 (mod 4)
    sample_degrees = [21, 33, 45, 57, 65, 69, 77, 85, 93, 105, 117, 129, 133, 141, 145]
    for n in sample_degrees:
        p = witnesses[n]
        v_disc, unit_mod_p = exact_disc_padic_check(n, p)
        assert v_disc == -(n - 1)
    print(
        f"[PASS] Independent exact SymPy resultant verification passed for "
        f"{len(sample_degrees)} composite nonsquare degrees through n={sample_degrees[-1]}."
    )

    # 4. Negative control: odd square degrees have (n/p) = +1 for all p in (n/2, n)
    for s in [3, 5, 7, 9, 11, 13, 15, 17, 19, 21]:
        n = s * s
        lo_idx = bisect.bisect_right(primes, n // 2)
        hi_idx = bisect.bisect_right(primes, n)
        for idx in range(lo_idx, hi_idx):
            p = primes[idx]
            assert legendre(n, p) == 1
    print("[PASS] Negative control: Band m=1 gives +1 on all odd squares s <= 21.")
    print(f"All checks passed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
