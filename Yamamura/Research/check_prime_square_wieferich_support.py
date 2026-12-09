#!/usr/bin/env python3
"""Exact arithmetic and analytic verification for prime-square cyclotomic norm support,
Wieferich-splitting constraints, Bands 1-6 collision immunity, and the Band-2 spectral
obstruction in the third dyadic quarter.

Companion script to:
  - research/strategies/prime-square-wieferich-support-and-band2-obstruction.md
  - research/failures/prime-square-band2-spectral-gap-obstruction.md
"""

import math
import time
import sympy as sp


def in_third_dyadic_quarter(n: int) -> bool:
    """Return True iff (3/2) * 2^k <= n < (7/4) * 2^k where 2^k <= n < 2^(k+1)."""
    k = n.bit_length() - 1
    if k < 2:
        return False
    return 3 * (1 << (k - 1)) <= n < 7 * (1 << (k - 2))


def odd_part(m: int) -> int:
    while m % 2 == 0:
        m //= 2
    return m


def poly_pow_mod(base: sp.Poly, exp: int, modp: sp.Poly, x: sp.Symbol, p: int) -> sp.Poly:
    res = sp.Poly(1, x, modulus=p)
    b = base % modp
    while exp > 0:
        if exp & 1:
            res = (res * b) % modp
        b = (b * b) % modp
        exp >>= 1
    return res


def check_theorem1_wolstenholme_and_wieferich():
    """Verify Theorem 1:
    1) q-adic Wolstenholme congruences mod q^2 for q = 5, 7 (exact resultants)
       and harmonic Wolstenholme congruence q^2 | H_{q-1} for q in {5..29}.
    2) Universal Wieferich-splitting support of R_{q^2} and non-Wieferich private
       witnesses in R_q for q = 3, 5, 7.
    """
    print("[1/5] Checking Theorem 1 (Wolstenholme mod-q^2 & Wieferich-splitting support)...")
    x = sp.Symbol("x")

    for q in (3, 5, 7):
        n = q * q
        L = math.lcm(*range(1, n + 1))
        A = sp.Poly(L + sum((L // k) * x**k for k in range(1, n + 1)), x)
        phi_q = sp.Poly(sp.cyclotomic_poly(q, x), x)
        phi_q2 = sp.Poly(sp.cyclotomic_poly(n, x), x)
        Rq = int(sp.resultant(phi_q, A, x))
        Rq2 = int(sp.resultant(phi_q2, A, x))

        # Oddness, q-coprimality, and direct gcd check
        assert Rq % 2 == 1 and Rq2 % 2 == 1
        assert Rq % q != 0 and Rq2 % q != 0
        assert math.gcd(Rq, Rq2) == 1

        # q^{2*phi(d)} Res(Phi_d, F_{q^2}) == 1 (mod q^2) for q >= 5
        L_qfree = L // (q * q)
        if q >= 5:
            lhs_q = (Rq * pow(L_qfree, -(q - 1), n)) % n
            lhs_q2 = (Rq2 * pow(L_qfree, -(q * (q - 1)), n)) % n
            assert lhs_q == 1, f"q={q}: expected 1 mod {n}, got {lhs_q}"
            assert lhs_q2 == 1, f"q={q}: expected 1 mod {n}, got {lhs_q2}"

        # Non-Wieferich private part of R_q
        fac_q = sp.factorint(Rq)
        nw_part = 1
        for p, v in fac_q.items():
            if pow(p, q - 1, n) != 1:
                nw_part *= p**v
                # By Theorem 1(2), p cannot divide R_{q^2}
                assert Rq2 % p != 0, f"Non-Wieferich prime {p} divided R_{n}!"
        is_sq = math.isqrt(nw_part) ** 2 == nw_part
        if q == 3:
            # Control: R_3(9) = 3137311 == 1 (mod 9) is purely Wieferich (nw_part == 1)
            assert nw_part == 1
        else:
            # Q3 prime squares q = 5, 7: R_q^nw is nonsquare -> certifies [R_q] != [R_{q^2}] without R_{q^2}
            assert not is_sq, f"q={q}: expected non-square R_q^nw"
        print(
            f"  q={q} (n={n}): gcd(R_q, R_q2)=1, "
            f"non-Wieferich odd-val primes={[p for p, v in fac_q.items() if v % 2 == 1 and pow(p, q - 1, n) != 1]}, "
            f"R_q^nw nonsquare={not is_sq}"
        )

        # For q=3, verify full factorization of R_9 satisfies p^2 == 1 (mod 9)
        if q == 3:
            fac_q2 = sp.factorint(Rq2)
            for p in fac_q2:
                assert pow(p, q - 1, n) == 1, f"q=3: prime {p} | R_9 failed p^2 == 1 mod 9"
            print(f"  q=3: full factor(R_9)={fac_q2}, all satisfy p^2 == 1 (mod 9)")

    for q in (5, 7, 11, 13, 17, 19, 23, 29):
        H_qm1 = sum(sp.Rational(1, j) for j in range(1, q))
        assert H_qm1.p % (q * q) == 0, f"Wolstenholme failed at q={q}"
    print("  Wolstenholme q^2 | H_{q-1} verified for q in {5, 7, 11, 13, 17, 19, 23, 29}.")


def check_theorem2_below_degree_exclusions():
    """Verify Theorem 2:
    1) Bands 1-3 have zero arithmetic candidates for p | R_{q^2}.
    2) Bands 1-6 have zero arithmetic candidates for p | gcd(R_q, R_{q^2}).
    3) Fermat and safe primes have zero below-degree odd-valuation collision candidates.
    4) Direct F_p[X] gcd replay for the only 2 arithmetic candidates in Q3 for q < 500.
    """
    print("[2/5] Checking Theorem 2 (Bands 1-6 collision immunity & below-degree budget)...")
    x = sp.Symbol("x")
    q3_primes = [q for q in sp.primerange(5, 500) if in_third_dyadic_quarter(q * q)]
    assert len(q3_primes) == 24

    fermat_or_safe = []
    below_deg_cands = []

    for q in q3_primes:
        n = q * q
        u = odd_part(q - 1)
        is_fermat_or_safe = (u == 1) or (q - 1 == 2 * u and sp.isprime(u))
        if is_fermat_or_safe:
            fermat_or_safe.append(q)

        for p in sp.primerange(3, n):
            if p == q:
                continue
            pe = p
            while pe * p <= n:
                pe *= p
            m = n // pe
            B = sp.n_order(p, q)
            wief = pow(p, B, n) == 1

            # Theorem 2(1): No prime in Bands 1-3 can have wief AND B <= m - 1
            if m <= 3:
                assert not (wief and B <= m - 1), f"Band 1-3 violation at q={q}, p={p}, m={m}"

            # Theorem 2(2): No prime in Bands 1-6 can have wief AND 2*B <= m - 1
            if m <= 6:
                assert not (wief and 2 * B <= m - 1), f"Band 1-6 violation at q={q}, p={p}, m={m}"

            # Theorem 2(4): Below-degree odd-valuation collision candidate
            if wief and (B % 2 == 1) and (2 * B + 1 <= m):
                assert not is_fermat_or_safe, f"Fermat/safe violation at q={q}, p={p}"
                assert 3 <= B <= (q - 3) // 2
                assert m >= 7
                below_deg_cands.append((q, p, pe, m, B))

        sols = [a for a in range(2, n) if pow(a, u, n) == 1]
        assert len(sols) == u - 1

    print(f"  Checked all {len(q3_primes)} Q3 primes q < 500; Fermat/safe primes={fermat_or_safe}.")
    print(f"  Total below-degree odd-valuation arithmetic candidates (q < 500): {len(below_deg_cands)}")
    assert below_deg_cands == [(331, 4483, 4483, 24, 11), (457, 2069, 2069, 100, 19)]

    for q, p, pe, m, B in below_deg_cands:
        coeffs = [pow(j, -1, p) for j in range(m, 0, -1)]
        Hm = sp.Poly(coeffs, x, modulus=p)
        Xpoly = sp.Poly(x, x, modulus=p)
        one = sp.Poly(1, x, modulus=p)
        g_q = sp.gcd(Hm, poly_pow_mod(Xpoly, q, Hm, x, p) - one)
        g_q2 = sp.gcd(Hm, poly_pow_mod(Xpoly, q * q, Hm, x, p) - one)
        assert g_q.degree() == 0 and g_q2.degree() == 0
        print(
            f"  Candidate (q={q}, p={p}, m={m}, B={B}): "
            f"gcd(H_m/X, X^q-1)=1, gcd(H_m/X, X^(q^2)-1)=1 (both excluded)."
        )


def check_theorem3_band2_spectral_obstruction():
    """Verify Theorem 3:
    1) Exact positive-definite extremal constant c_opt = 2 sinh(a) / 6^(1/4) vs PR #283 c_main.
    2) Exact zero-prime-sum autocorrelation lower bound sqrt(6) log(2) / sqrt(log(3/2)) > 2.666.
    3) Archimedean constant C_0 = log(pi) - psi_Gamma(1/4) < 5.38.
    """
    print("[3/5] Checking Theorem 3 (Sharp Band-2 spectral obstruction constants)...")
    a = 0.25 * math.log(1.5)
    c_main = (16.0 * math.sinh(a / 2.0) ** 2) / (2.0 * a * (6.0 ** 0.25))
    c_opt = (2.0 * math.sinh(a)) / (6.0 ** 0.25)
    gap_main = math.log(2.0) / c_main
    gap_opt = math.log(2.0) / c_opt

    assert math.log(1.5) < math.log(2.0)
    autocorr_ratio = math.sqrt(6.0) * math.log(2.0) / math.sqrt(math.log(1.5))

    gamma_E = 0.5772156649015329
    psi_quarter = -gamma_E - math.pi / 2.0 - 3.0 * math.log(2.0)
    C0 = math.log(math.pi) - psi_quarter

    assert abs(c_main - 0.1296455207) < 1e-8
    assert abs(c_opt - 0.1297567500) < 1e-6
    assert abs(gap_main - 5.34648) < 1e-4
    assert abs(gap_opt - 5.34190) < 1e-4
    assert abs(autocorr_ratio - 2.66639) < 1e-4
    assert 5.37 < C0 < 5.38

    print(f"  c_main (PR #283 triangle) = {c_main:.10f}, gap = {gap_main:.6f}x")
    print(f"  c_opt  (exact pos-def)    = {c_opt:.10f}, gap = {gap_opt:.6f}x")
    print(f"  Zero-prime-sum autocorrelation lower bound = {autocorr_ratio:.6f}x (> 2.66x)")
    print(f"  Archimedean constant C_0 = {C0:.6f} (< 5.38)")


def check_theorem4_unconditional_D_gt_1_controls():
    """Verify Theorem 4:
    1) p=3 Band-2 (q == 2 mod 3, 2*3^e <= q^2 < 3^(e+1)):
       (R_q/3) = (R_{q^2}/3) = -1, forcing D == 2 (mod 3), D > 1.
    2) p=5 Band-2 (q == 3 mod 4, 2*5^e <= q^2 < 3*5^e):
       (R_q/5) = (3(2^q+1)/5) = (3/5) = -1 while (disc/5) = +1, forcing (D/5) = -1, D > 1.
    """
    print("[4/5] Checking Theorem 4 (Unconditional D > 1 controls at p = 3, 5)...")
    q, n = 5, 25
    assert in_third_dyadic_quarter(n) and q % 3 == 2 and 2 * 3**2 <= n < 3**3
    L = math.lcm(*range(1, n + 1))
    x = sp.Symbol("x")
    A = sp.Poly(L + sum((L // k) * x**k for k in range(1, n + 1)), x)
    R5 = int(sp.resultant(sp.Poly(sp.cyclotomic_poly(5, x), x), A, x))
    R25 = int(sp.resultant(sp.Poly(sp.cyclotomic_poly(25, x), x), A, x))
    assert R5 % 3 == 2 and R25 % 3 == 2
    assert (R5 * R25) % 3 == 1
    print(f"  q=5 (n=25, Band 2 at p=3): R_5 mod 3 = {R5 % 3}, R_25 mod 3 = {R25 % 3}, product mod 3 = 1.")

    q2 = 463
    n2 = q2 * q2
    assert sp.isprime(q2) and in_third_dyadic_quarter(n2)
    assert q2 % 4 == 3 and 2 * 5**7 <= n2 < 3 * 5**7
    phi_2q_mod5 = ((pow(2, q2, 15) + 1) // 3) % 5
    full_mod5 = ((pow(2, n2, 15) + 1) // 3) % 5
    assert sp.legendre_symbol(phi_2q_mod5, 5) == -1
    assert sp.legendre_symbol(full_mod5, 5) == 1
    print(f"  q=463 (n={n2}, Q3, Band 2 at p=5): (R_q/5)=-1, (disc/5)=+1 -> D > 1 unconditionally.")


def check_band2_singular_witness_n25():
    """Verify Theorem 2(3) Automatic Band 2-6 Singular Witness at n = 25, p = 11."""
    print("[5/5] Checking Theorem 2(3) (Automatic Band-2 singular witness at n = 25, p = 11)...")
    q, n, p = 5, 25, 11
    assert 2 * p <= n < 3 * p
    z0 = (-2) % 121
    f0 = (pow(z0, 5, 121) - 1) % 121
    df0 = (5 * pow(z0, 4, 121)) % 121
    zeta = (z0 - f0 * pow(df0, -1, 121)) % 121
    assert pow(zeta, 5, 121) == 1 and zeta % 11 == 9

    val = (pow(zeta, p, 121) + pow(zeta, 2 * p, 121) * pow(2, -1, 121)) % 121
    harm = 1
    for k in range(1, n + 1):
        if k % p != 0:
            harm = (harm + pow(zeta, k, 11) * pow(k, -1, 11)) % 11
    val = (val + p * harm) % 121
    assert val % 11 == 0 and val != 0
    print(f"  n=25, p=11: zeta={zeta} (mod 121), 11*F_25(zeta) == {val} (mod 121) -> v_11(R_5)=1, p not dividing R_25.")


def main():
    t0 = time.perf_counter()
    check_theorem1_wolstenholme_and_wieferich()
    check_theorem2_below_degree_exclusions()
    check_theorem3_band2_spectral_obstruction()
    check_theorem4_unconditional_D_gt_1_controls()
    check_band2_singular_witness_n25()
    dt = time.perf_counter() - t0
    print(f"\nALL CHECKS PASSED in {dt:.3f}s.")


if __name__ == "__main__":
    main()
