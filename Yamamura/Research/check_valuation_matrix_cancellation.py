#!/usr/bin/env python3
"""
Exact verification script for:
  research/strategies/valuation-matrix-cancellation-and-character-blocks.md

Checks:
  1. Theorem 1: F2 valuation-matrix cut-rank, bipartite incidence lower bounds,
     and sharpness of the |P_cross| = 1, |H_act| = 1 extremal construction.
  2. Theorem 2: Prime-power tower n = q^{2a}:
     - exact non-ramification v_q(R_{q^j}(q^{2a})) = 0 for all 1 <= j <= 2a;
     - Wieferich-depth triangular filter j <= w(p) + a - 1;
     - small-prime simultaneous-collision degree bound sum_{j in S_p} ord_{q^j}(p) <= m - 1.
  3. Theorem 3A: Four-quadrant character-block zero pattern on n = 225 = 3^2 * 5^2.
  4. Theorem 3B:
     - exact mod-8 dyadic quarter law C(m^2) == 3, 7, 1, 5 (mod 8) for b(m^2) = 4, 5, 6, 7
       across all odd m in [3, 21];
     - exact integer non-squareness of C(9), C(25), C(49) (covering b=6 cases m=5, 7);
     - explicit unconditional b=6 infinite-tower witnesses (m, q, a) with (C(m^2)/q) = -1;
     - direct polynomial resultant cross-check on an actual b=6 degree n = 9 * 53^2 = 25281.
"""

from __future__ import annotations

import math
import random
import time
import tracemalloc
from functools import reduce
import sympy as sp


def lcm_upto(n: int) -> int:
    return math.lcm(*range(1, n + 1))


def dyadic_quarter(n: int) -> int:
    """Return b in {4, 5, 6, 7} such that b * 2^{k-2} <= n < (b+1) * 2^{k-2}."""
    k = n.bit_length() - 1
    assert k >= 2
    return n >> (k - 2)


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def poly_mod_xn_minus_1_coeffs(n: int, mod_n: int, modulus: int | None = None) -> list[int]:
    """
    Return coefficient list [c_0, c_1, ..., c_{mod_n - 1}] of
    A(X) = L_n * F_n(X) reduced modulo (X^{mod_n} - 1), optionally modulo `modulus`.
    """
    L = lcm_upto(n)
    coeffs = [0] * mod_n
    coeffs[0] = L % modulus if modulus else L
    for j in range(1, n + 1):
        term = L // j
        if modulus:
            coeffs[j % mod_n] = (coeffs[j % mod_n] + term) % modulus
        else:
            coeffs[j % mod_n] += term
    return coeffs


def resultant_mod_p(f_coeffs: list[int], g_coeffs: list[int], p: int) -> int:
    """Compute Res(f, g) mod p for integer coefficient lists [c_0, c_1, ...] via SymPy GF(p)."""
    x = sp.Symbol("x")
    F = sp.Poly(list(reversed([c % p for c in f_coeffs])), x, modulus=p)
    G = sp.Poly(list(reversed([c % p for c in g_coeffs])), x, modulus=p)
    if F.is_zero or G.is_zero:
        return 0
    return int(sp.resultant(F, G, modulus=p)) % p


def f2_rank(rows: list[int]) -> int:
    """Gaussian elimination over F_2 for a list of bitmask rows."""
    basis: dict[int, int] = {}
    for r in rows:
        v = r
        while v:
            lsb = v & -v
            if lsb in basis:
                v ^= basis[lsb]
            else:
                basis[lsb] = v
                break
    return len(basis)


def check_theorem_1() -> None:
    print("=== Checking Theorem 1 (F2 Cut-Rank, Bipartite Incidences, Sharpness) ===")
    for k in range(2, 7):
        s_mask = (1 << k) - 1
        h_mask = 1 << k
        rows = [(1 << i) | (1 << (i + 1)) for i in range(k - 1)]
        rows.append((1 << (k - 1)) | (1 << k))

        for r in rows:
            assert bin(r).count("1") % 2 == 0 and bin(r).count("1") >= 2

        s_rows = [r & s_mask for r in rows]
        rank_s = f2_rank(s_rows)
        p_int = [r for r in rows if (r & s_mask) and not (r & h_mask)]
        p_cross = [r for r in rows if (r & s_mask) and (r & h_mask)]
        p_odd = [r for r in p_cross if bin(r & s_mask).count("1") % 2 == 1]
        rho_int = f2_rank([r & s_mask for r in p_int])
        h_act = bin(reduce(lambda a, b: a | b, [r & h_mask for r in p_cross], 0)).count("1")
        incidences = sum(bin(r).count("1") for r in rows if (r & s_mask))

        assert rank_s == k
        assert rho_int == k - 1
        assert len(p_cross) == 1 == k - rho_int
        assert len(p_odd) == 1
        assert h_act == 1
        assert incidences == 2 * k
    print("  [PASS] Sharpness extremal matrices verified for |S| = 2..6 (|P_cross|=1, |H_act|=1, edges=2|S|).")

    rng = random.Random(20261209)
    checked = 0
    for _ in range(200):
        k = rng.randint(2, 6)
        m_h = rng.randint(1, 5)
        n_cols = k + m_h
        s_mask = (1 << k) - 1
        h_mask = ((1 << n_cols) - 1) ^ s_mask
        rows = []
        while f2_rank([r & s_mask for r in rows]) < k:
            r = rng.randint(1, (1 << n_cols) - 1)
            if bin(r).count("1") % 2 == 1:
                r ^= 1 << rng.randint(0, n_cols - 1)
            if r and r not in rows:
                rows.append(r)
        p_int = [r for r in rows if (r & s_mask) and not (r & h_mask)]
        p_cross = [r for r in rows if (r & s_mask) and (r & h_mask)]
        p_odd = [r for r in p_cross if bin(r & s_mask).count("1") % 2 == 1]
        rho_int = f2_rank([r & s_mask for r in p_int])
        rho_cross = f2_rank([r & s_mask for r in p_cross])
        incidences = sum(bin(r).count("1") for r in rows if (r & s_mask))

        assert rho_int <= k - 1
        assert len(p_int) + len(p_cross) >= k
        assert len(p_cross) >= rho_cross >= k - rho_int >= 1
        assert len(p_odd) >= 1
        assert incidences >= 2 * k
        checked += 1
    print(f"  [PASS] Theorem 1 cut-rank & incidence inequalities verified on {checked} full-rank zero-sum F2 matrices.")


def check_theorem_2() -> None:
    print("=== Checking Theorem 2 (Prime-Power Tower n = q^{2a}) ===")
    x = sp.Symbol("x")

    for q, a in [(3, 2), (5, 2), (3, 3)]:
        n = q ** (2 * a)
        L = lcm_upto(n)
        A_mod_q = poly_mod_xn_minus_1_coeffs(n, n, modulus=q)
        expected_const = (L // n) % q
        assert expected_const != 0
        assert A_mod_q[0] == expected_const and all(c == 0 for c in A_mod_q[1:])
        for j in range(1, 2 * a + 1):
            phi_d = (q - 1) * (q ** (j - 1))
            r_mod_q = pow(expected_const, phi_d, q)
            assert r_mod_q != 0 and legendre(r_mod_q, q) == 1

        collisions = []
        for p in sp.primerange(3, n + 1):
            if p == q:
                continue
            pe = 1
            while pe * p <= n:
                pe *= p
            m = n // pe

            B = 1
            cur = p % q
            while cur != 1:
                cur = (cur * p) % q
                B += 1
            val = pow(p, B) - 1
            w = 0
            while val % q == 0:
                val //= q
                w += 1

            hm_coeffs = [0] + [pow(i, -1, p) for i in range(1, m + 1)]
            Hm = sp.Poly(list(reversed(hm_coeffs)), x, modulus=p)

            dividing_js = []
            for j in range(1, 2 * a + 1):
                d = q ** j
                phi_poly = sp.Poly(sp.cyclotomic_poly(d, x), x, modulus=p)
                g = sp.gcd(phi_poly, Hm)
                if g.degree() > 0:
                    dividing_js.append(j)
                    assert j <= w + a - 1, f"Bound failed at n={n}, p={p}, j={j}, w={w}, a={a}"

            if dividing_js:
                deg_sum = sum(B * (q ** max(0, j - w)) for j in dividing_js)
                assert deg_sum <= m - 1, f"Degree bound failed at n={n}, p={p}"
                if len(dividing_js) >= 2:
                    collisions.append((p, m, B, w, dividing_js, deg_sum))

        print(
            f"  [PASS] n = {q}^{2*a} = {n}: v_{q}(R_d)=0 for all d|n; "
            f"Wieferich-depth filter & degree budget verified for all odd p <= {n} "
            f"(multi-index collisions found: {len(collisions)})."
        )


def check_theorem_3a() -> None:
    print("=== Checking Theorem 3A (Four-Quadrant Character-Block Decomposition at n = 225) ===")
    n = 225  # 3^2 * 5^2
    x = sp.Symbol("x")
    c9 = poly_mod_xn_minus_1_coeffs(n, 9)
    c25 = poly_mod_xn_minus_1_coeffs(n, 25)
    A9 = sp.Poly(list(reversed(c9)), x)
    A25 = sp.Poly(list(reversed(c25)), x)
    R3 = int(sp.resultant(sp.Poly(sp.cyclotomic_poly(3, x), x), A9))
    R9 = int(sp.resultant(sp.Poly(sp.cyclotomic_poly(9, x), x), A9))
    R5 = int(sp.resultant(sp.Poly(sp.cyclotomic_poly(5, x), x), A25))
    R25 = int(sp.resultant(sp.Poly(sp.cyclotomic_poly(25, x), x), A25))
    assert R3 > 0 and R9 > 0 and R5 > 0 and R25 > 0

    for p in sp.primerange(7, 226):
        s3 = legendre(p, 3)
        s5 = legendre(p, 5)
        for d, Rd in [(3, R3), (9, R9), (5, R5), (25, R25)]:
            v = 0
            tmp = Rd
            while tmp % p == 0:
                tmp //= p
                v += 1
            if d % 3 == 0 and s3 == -1:
                assert v % 2 == 0, f"Quadrant violation at p={p}, d={d}"
            if d % 5 == 0 and s5 == -1:
                assert v % 2 == 0, f"Quadrant violation at p={p}, d={d}"

    def unit_part(val: int, q: int) -> int:
        while val % q == 0:
            val //= q
        return val

    chi5_T5 = legendre(unit_part(R3 * R9, 5), 5)
    chi3_T3 = legendre(unit_part(R5 * R25, 3), 3)
    print(
        f"  [PASS] n = 225: R_3 ({R3.bit_length()}b), R_9 ({R9.bit_length()}b), "
        f"R_5 ({R5.bit_length()}b), R_25 ({R25.bit_length()}b); "
        f"four-quadrant parity verified for all p <= 225; "
        f"chi_5(R_{{T_5}}) = {chi5_T5:+d}, chi_3(R_{{T_3}}) = {chi3_T3:+d}."
    )


def c_of_m2_mod_p(m: int, p: int) -> int:
    """Compute C(m^2) = Res(Q_{m^2}, L_{m^2} H_{m^2}) mod p for prime p > m^2."""
    M = m * m
    assert p > M
    L = lcm_upto(M)
    h_coeffs = [0] + [(L // i) % p for i in range(1, M + 1)]
    q_coeffs = [1] * M
    return resultant_mod_p(q_coeffs, h_coeffs, p)


def exact_c_of_m2(m: int) -> int:
    """Compute exact integer C(m^2) = Res(Q_{m^2}, L_{m^2} H_{m^2})."""
    M = m * m
    L = lcm_upto(M)
    x = sp.Symbol("x")
    Q = sp.Poly([1] * M, x)
    H = sp.Poly(list(reversed([0] + [L // i for i in range(1, M + 1)])), x)
    return int(sp.resultant(Q, H))


def c_of_m2_mod_8_via_poly(m: int) -> int:
    """Compute Res(Q_{m^2}(Y), g_b(Y)) mod 8 by exact integer resultant."""
    M = m * m
    b = dyadic_quarter(M)
    table = {1: 4, 2: 2, 3: 4, 4: 1, 5: 4, 6: 6, 7: 4}
    x = sp.Symbol("x")
    g_coeffs = [0] + [table[r] for r in range(1, b + 1)]
    G = sp.Poly(list(reversed(g_coeffs)), x)
    Q = sp.Poly([1] * M, x)
    return int(sp.resultant(Q, G)) % 8


def check_theorem_3b() -> None:
    print("=== Checking Theorem 3B (Mod-8 Law of C(m^2) & Unconditional b=6 Family) ===")
    expected_mod8 = {4: 3, 5: 7, 6: 1, 7: 5}

    for m in range(3, 22, 2):
        M = m * m
        b = dyadic_quarter(M)
        val_mod8 = c_of_m2_mod_8_via_poly(m)
        assert val_mod8 == expected_mod8[b], f"Mod-8 mismatch at m={m}, b={b}: got {val_mod8}"
    print("  [PASS] Dyadic quarter law C(m^2) == 3, 7, 1, 5 (mod 8) verified for all odd m in [3, 21].")

    exact_C = {}
    for m in [3, 5, 7]:
        C = exact_c_of_m2(m)
        M = m * m
        b = dyadic_quarter(M)
        assert C > 0 and C % 2 == 1
        assert C % 8 == expected_mod8[b]
        r = math.isqrt(C)
        assert r * r != C, f"C({M}) unexpectedly square!"
        exact_C[m] = C
        print(f"  [PASS] Exact C({M}) (m={m}, b={b}): {C.bit_length()} bits, mod 8 = {C % 8}, non-square verified.")

    print("  Explicit unconditional b=6 infinite-tower witnesses (n = m^2 * q^{2a}):")
    for m in [3, 5, 7, 9, 11]:
        M = m * m
        q = sp.nextprime(M)
        while True:
            c_mod_q = exact_C[m] % q if m in exact_C else c_of_m2_mod_p(m, q)
            if c_mod_q != 0 and legendre(c_mod_q, q) == -1:
                break
            q = sp.nextprime(q)
        b6_as = []
        a = 1
        while len(b6_as) < 3:
            if dyadic_quarter(M * (q ** (2 * a))) == 6:
                b6_as.append(a)
            a += 1
        print(
            f"    m={m:2d} (M={M:3d}, b(M)={dyadic_quarter(M)}), q={q:3d}: "
            f"(C(M)/q) = -1; first b=6 exponents a = {b6_as} "
            f"(smallest b=6 n = {M * q**(2*b6_as[0])})"
        )

    C9 = exact_C[3]
    q_direct = None
    for q in sp.primerange(11, 200):
        if legendre(C9 % q, q) == -1 and dyadic_quarter(9 * q * q) == 6:
            q_direct = q
            break
    assert q_direct is not None
    n_direct = 9 * q_direct * q_direct
    assert dyadic_quarter(n_direct) == 6

    coeffs_mod_q = poly_mod_xn_minus_1_coeffs(n_direct, 9, modulus=q_direct)
    q9_coeffs = [1] * 9
    r_tq_mod_q = resultant_mod_p(q9_coeffs, coeffs_mod_q, q_direct)
    assert r_tq_mod_q != 0
    assert legendre(r_tq_mod_q, q_direct) == -1
    assert legendre(r_tq_mod_q, q_direct) == legendre(C9 % q_direct, q_direct)
    print(
        f"  [PASS] Direct b=6 cross-check at n = 9 * {q_direct}^2 = {n_direct} (b=6): "
        f"R_{{T_{q_direct}}}(n) == {r_tq_mod_q} (mod {q_direct}), "
        f"chi_{q_direct}(R_{{T_{q_direct}}}) = -1 == (C(9)/{q_direct})."
    )


def main() -> None:
    t0 = time.perf_counter()
    tracemalloc.start()

    check_theorem_1()
    check_theorem_2()
    check_theorem_3a()
    check_theorem_3b()

    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    elapsed = time.perf_counter() - t0
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s (peak Python memory: {peak / (1024 * 1024):.2f} MiB).")


if __name__ == "__main__":
    main()
