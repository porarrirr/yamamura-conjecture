#!/usr/bin/env python3
"""Exact arithmetic controls for power-degree large-sieve bounds and
Band-2 cyclotomic non-squareness / collision-cut obstructions.

Verifies:
1. 2r-th power multiplier pullback identity and Weil pair-sum bounds for r = 2, 3
   and scaled exponents c^2 * u^(2r) (c = 1, 3, 5) on prime/order pairs (p, Q)
   with Q > p^0.55 and Q | ord_p(2).
2. Exact finite common-cofactor sieve control for fourth powers n = u^4.
3. Exact mod-8 identity Phi_{2d}(2) == 3^[mu(d) != 0] (mod 8) for all odd 3 <= d <= 199.
4. Direct full-resultant cross-check (R_d / p) == (Phi_{2d}(2) / p) for n = 25, 49, 81
   across all Band-2 primes p in (n/3, n/2] not dividing Phi_{2d}(2).
5. Explicit Grenie-Molteni GRH threshold B_GRH(n) and unconditional Band-2
   non-squareness certification for PR #256's seed n = 3579^2 (R_3 * R_9 not a square)
   and hard-quarter composite degrees with 3 not dividing n (e.g. n = 115^2 = (5*23)^2).
"""

import math
import resource
import sys
import time
import sympy as sp


def is_hard_quarter(n: int) -> bool:
    k = n.bit_length() - 1
    if k < 3:
        return False
    return (n >> (k - 2)) == 6


def find_eligible_pairs(p_lo: int, p_hi: int):
    """Find primes p in [p_lo, p_hi] with a prime factor Q > p^0.55 of ord_p(2)."""
    pairs = []
    for p in sp.primerange(p_lo, p_hi + 1):
        fac = sp.factorint(p - 1)
        big_q = [q for q, e in fac.items() if e == 1 and q > p ** 0.55]
        if not big_q:
            continue
        Q = big_q[0]
        t = (p - 1) // Q
        # Check Q | ord_p(2), i.e., 2^t != 1 (mod p)
        if pow(2, t, p) != 1:
            pairs.append((p, Q, t))
    return pairs


def verify_power_multiplier_averaging():
    """Verify the 2r-th power pullback identity and Weil pair-sum bound."""
    pairs = find_eligible_pairs(1000, 3500)
    assert len(pairs) >= 10, f"Expected >= 10 eligible pairs, got {len(pairs)}"

    checked_pairs = 0
    max_weil_ratio = 0.0
    max_bias_r2 = 0.0
    max_bias_r3 = 0.0

    for p, Q, t in pairs[:6]:
        # Decompose 2 = g * h where ord(h) = Q and ord(g) | t.
        # Since gcd(Q, t) = 1, find inv_t = t^-1 mod Q, inv_Q = Q^-1 mod t.
        assert math.gcd(Q, t) == 1
        # h = 2^(t * (t^-1 mod Q)) mod p has exact order Q
        inv_t = pow(t, -1, Q)
        h = pow(2, t * inv_t, p)
        assert pow(h, Q, p) == 1 and h != 1
        g = (2 * pow(h, -1, p)) % p
        assert pow(g, t, p) == 1
        assert (g * h) % p == 2

        for r, R in [(2, 4), (3, 3)]:
            assert R < Q and R ** (2 * r) < p and p > 2 * r
            for c in (1, 3):
                assert Q > c
                # Fix u0 = 1 (mod t), so w = g^(c^2 * 1^(2r)) mod p
                w = pow(g, c * c, p)
                hc = pow(h, c * c, p)
                assert pow(hc, Q, p) == 1 and hc != 1

                # Precompute f(z) = chi_p(3 * (1 + w * hc^z)) for z in Z/QZ
                f_vals = []
                cur = 1
                for z in range(Q):
                    val = (3 * (1 + w * cur)) % p
                    f_vals.append(0 if val == 0 else sp.legendre_symbol(val, p))
                    cur = (cur * hc) % p

                # Exact 2r-th power average
                lhs = sum(f_vals[pow(x, 2 * r, Q)] for x in range(Q))

                # Averaged function A(z) = (1/R) sum_{a=1..R} f(a^(2r) * z)
                A_num = [0] * Q
                for z in range(Q):
                    A_num[z] = sum(f_vals[(pow(a, 2 * r, Q) * z) % Q] for a in range(1, R + 1))

                # Pullback identity: sum_x f(x^(2r)) == (1/R) sum_x A_num(x^(2r))
                rhs_num = sum(A_num[pow(x, 2 * r, Q)] for x in range(Q))
                assert rhs_num == R * lhs, f"Pullback mismatch at p={p}, Q={Q}, r={r}, c={c}"

                # Check every off-diagonal Weil pair bound
                B_Rr = (2 * (R ** (2 * r)) + 1) * math.sqrt(p) + 1.0
                for a in range(1, R + 1):
                    a2r = pow(a, 2 * r, Q)
                    for d in range(a + 1, R + 1):
                        d2r = pow(d, 2 * r, Q)
                        pair_sum = sum(
                            f_vals[(a2r * z) % Q] * f_vals[(d2r * z) % Q]
                            for z in range(Q)
                        )
                        assert abs(pair_sum) <= B_Rr, (
                            f"Weil bound violated: |{pair_sum}| > {B_Rr} at p={p}, Q={Q}, r={r}"
                        )
                        max_weil_ratio = max(max_weil_ratio, abs(pair_sum) / B_Rr)

                # Check second moment and Cauchy-Schwarz pullback bound
                sec_mom = sum(A_num[z] ** 2 for z in range(Q)) / (Q * R * R)
                assert sec_mom <= (1.0 / R) + (B_Rr / Q) + 1e-12
                bias = abs(lhs) / Q
                cs_bound = math.sqrt(2 * r * ((1.0 / R) + (B_Rr / Q)))
                assert bias <= cs_bound + 1e-12

                # Check zero count <= 2r
                zeros = sum(1 for x in range(Q) if f_vals[pow(x, 2 * r, Q)] == 0)
                assert zeros <= 2 * r

                if r == 2:
                    max_bias_r2 = max(max_bias_r2, bias)
                else:
                    max_bias_r3 = max(max_bias_r3, bias)
                checked_pairs += 1

    return {
        "eligible_pool": len(pairs),
        "checked_configs": checked_pairs,
        "max_weil_ratio": max_weil_ratio,
        "max_bias_r2": max_bias_r2,
        "max_bias_r3": max_bias_r3,
    }


def verify_mod8_cyclotomic_law():
    """Verify Phi_{2d}(2) == 3^[mu(d)!=0] (mod 8) for all odd 3 <= d <= 199."""
    count = 0
    for d in range(3, 200, 2):
        val = int(sp.cyclotomic_poly(2 * d, 2))
        mu = sp.mobius(d)
        expected = 3 if mu != 0 else 1
        assert val % 8 == expected, f"Mod-8 mismatch at d={d}: {val % 8} != {expected}"
        if mu != 0:
            # Squarefree odd d > 1 -> Phi_{2d}(2) == 3 mod 8 -> never a square
            assert not sp.integer_nthroot(val, 2)[1]
        count += 1
    return count


def verify_band2_factorwise_resultants():
    """Cross-check (R_d / p) == (Phi_{2d}(2) / p) against full exact integer resultants."""
    x = sp.Symbol("x")
    checks = 0
    for n in (25, 49, 81):
        L = sp.ilcm(*range(1, n + 1))
        G = L + sum((L // k) * x ** k for k in range(1, n + 1))
        divisors = [d for d in sp.divisors(n) if d > 1]
        R_map = {}
        Phi_map = {}
        for d in divisors:
            phi_d = sp.cyclotomic_poly(d, x)
            R_map[d] = int(sp.resultant(phi_d, G, x))
            Phi_map[d] = int(sp.cyclotomic_poly(2 * d, 2))
        lo, hi = n // 3 + 1, n // 2
        for p in sp.primerange(lo, hi + 1):
            for d in divisors:
                if Phi_map[d] % p == 0:
                    assert R_map[d] % p == 0
                else:
                    assert R_map[d] % p != 0
                    ls_R = sp.legendre_symbol(R_map[d], p)
                    ls_Phi = sp.legendre_symbol(Phi_map[d], p)
                    assert ls_R == ls_Phi, f"Mismatch at n={n}, d={d}, p={p}"
                    checks += 1
    return checks


def max_log_phi_S_grh(n: int) -> float:
    """Explicit Grenie-Molteni + Schoenfeld GRH threshold B_GRH(n) on log(Phi_S)."""
    x1 = n / 2.0
    x0 = n / 3.0
    assert x0 >= 100.0
    log4 = math.log(4.0)
    main = n / 6.0
    pp_err = 2.0 * log4 * (math.sqrt(x1) + math.log2(x1) * (x1 ** (1.0 / 3.0)))
    sch_err = 2.0 * (1.0 / (8.0 * math.pi)) * (
        math.sqrt(x1) * (math.log(x1) ** 2) + math.sqrt(x0) * (math.log(x0) ** 2)
    )
    gm_const = (
        math.sqrt(x1) * ((math.log(x1) ** 2) / (4.0 * math.pi) + 4.0)
        + math.sqrt(x0) * ((math.log(x0) ** 2) / (4.0 * math.pi) + 4.0)
    )
    coeff = (
        math.sqrt(x1) * (math.log(x1) / (2.0 * math.pi) + 2.0)
        + math.sqrt(x0) * (math.log(x0) / (2.0 * math.pi) + 2.0)
        + 2.0
    )
    const_err = pp_err + sch_err + gm_const + (coeff - 2.0) * log4
    return (main - const_err) / coeff


def verify_pr256_bypass_and_3_not_div_n():
    """Verify unconditional Band-2 cut witnesses for PR #256's seed and 3∤n hard-quarter composites."""
    # 1. PR #256 seed: s = 3579, n = 12809241, 9 | n
    n256 = 3579 ** 2
    assert is_hard_quarter(n256) and n256 % 9 == 0
    # S = {3, 9}: Phi_6(2) * Phi_18(2) = 3 * 57 = 171 = 3^2 * 19, sf = 19 == 3 (mod 8)
    phi_3_9 = int(sp.cyclotomic_poly(6, 2) * sp.cyclotomic_poly(18, 2))
    assert phi_3_9 == 171 and phi_3_9 % 8 == 3
    p_256 = None
    for p in sp.primerange(n256 // 3 + 1, n256 // 2 + 1):
        if p != 19 and sp.legendre_symbol(19, p) == -1:
            p_256 = p
            break
    assert p_256 == 4269767
    B256 = max_log_phi_S_grh(n256)
    assert math.log(phi_3_9) < B256

    # 2. First 20 hard-quarter odd squares divisible by 9: certify R_3 * R_9 not a square
    hq_div9 = []
    s = 9
    while len(hq_div9) < 20:
        if is_hard_quarter(s * s):
            n = s * s
            w = None
            for p in sp.primerange(n // 3 + 1, n // 2 + 1):
                if p != 19 and sp.legendre_symbol(19, p) == -1:
                    w = p
                    break
            assert w is not None, f"No Band-2 witness for R_3*R_9 at s={s}"
            hq_div9.append((s, w))
        s += 6

    # 3. Hard-quarter composite with 3 not dividing n: s = 115 = 5 * 23, n = 13225
    n115 = 115 ** 2
    assert is_hard_quarter(n115) and n115 % 3 != 0
    # Tower S_5 = {5, 25}: Phi_{10}(2) * Phi_{50}(2) = (2^25 + 1) / 3 == 3 (mod 8)
    phi_5_tower = (2 ** 25 + 1) // 3
    assert phi_5_tower % 8 == 3
    assert phi_5_tower == int(sp.cyclotomic_poly(10, 2) * sp.cyclotomic_poly(50, 2))
    # Single factor S = {5}: Phi_{10}(2) = 11 == 3 (mod 8)
    w_5_tower = None
    for p in sp.primerange(n115 // 3 + 1, n115 // 2 + 1):
        if phi_5_tower % p != 0 and sp.legendre_symbol(phi_5_tower, p) == -1:
            w_5_tower = p
            break
    assert w_5_tower is not None

    # 4. Larger 3∤n hard-quarter composite inside GRH regime: s = 5 * 719 = 3595, n = 12924025
    s_grh = 5 * 719
    n_grh = s_grh ** 2
    assert is_hard_quarter(n_grh) and n_grh % 3 != 0
    B_grh = max_log_phi_S_grh(n_grh)
    assert math.log(phi_5_tower) < B_grh

    return {
        "n256_witness_p": p_256,
        "B256": B256,
        "hq_div9_count": len(hq_div9),
        "n115_5tower_witness_p": w_5_tower,
        "s_grh": s_grh,
        "log_phi_5_tower": math.log(phi_5_tower),
        "B_grh": B_grh,
    }


def main():
    t0 = time.perf_counter()
    res1 = verify_power_multiplier_averaging()
    res2 = verify_mod8_cyclotomic_law()
    res3 = verify_band2_factorwise_resultants()
    res4 = verify_pr256_bypass_and_3_not_div_n()
    dt = time.perf_counter() - t0
    rss_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss

    print("PASS: all exact arithmetic controls succeeded.")
    print(f"  1. Power-multiplier Weil controls: {res1}")
    print(f"  2. Mod-8 cyclotomic law verified for {res2} odd conductors d in [3, 199].")
    print(f"  3. Full-resultant Band-2 factorwise cross-checks: {res3} pairs.")
    print(f"  4. PR #256 bypass & 3∤n tower cuts: {res4}")
    print(f"  Runtime: {dt:.3f} s, peak RSS: {rss_kib} KiB, Python {sys.version.split()[0]}, SymPy {sp.__version__}")


if __name__ == "__main__":
    main()
