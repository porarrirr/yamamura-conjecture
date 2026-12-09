#!/usr/bin/env python3
"""
Deterministic verification script for:
  research/strategies/band2-obstructions-inflation-and-collision-immunity.md
  research/failures/multi-band-grh-and-large-sieve-pointwise-barriers.md

Verifies:
1. Simultaneous multi-band all-exponent countermodel (Theorem 1a) for m=2..6 at n=101^2.
2. Exact extremal Weil explicit-formula constants c_opt^PD(m) and 2*c_opt^PD(m) vs log(m) (Theorem 1b).
3. Unconditional Band-2 prime-power inflation (Theorem 2a) across odd seeds s0 in [7..99] for k=0..4.
4. Universal non-Wieferich odd-valuation parity of C_n = (2^n+1)/3 (Theorem 2b) including ramified l|s.
5. Exhaustive classification of zero-witness Band-2 primes p <= 2000 (Proposition 2.2) and e=1 counterexamples.
6. Unconditional six-band cyclotomic collision immunity: ord_q(p) + ord_{q^2}(p) >= 6 for all primes
   5 <= q < 200 and all primes p <= q^2 (p != q) (Theorem 3).
"""

import math
from sympy import primerange, legendre_symbol, n_order, factorint


def check_band2_witness(n: int, p: int):
    pe = p
    e = 1
    while 3 * pe <= n:
        pe *= p
        e += 1
    if not (2 * pe <= n < 3 * pe):
        return False, e
    val = (3 * (pow(2, n, p) + 1)) % p
    return (val != 0 and legendre_symbol(val, p) == -1), e


def verify_multiband_countermodel(n: int = 101 * 101):
    print(f"[1] Simultaneous multi-band countermodel at n={n}:")
    for m in range(2, 7):
        S_m = set()
        e = 1
        while True:
            lo = math.ceil((n / (m + 1)) ** (1 / e))
            hi = math.floor((n / m) ** (1 / e))
            if hi < m + 1:
                break
            for p in primerange(max(m + 1, lo), hi + 1):
                if m * (p ** e) <= n < (m + 1) * (p ** e):
                    S_m.add(p)
            e += 1
        P_m = 1
        for p in S_m:
            P_m *= p
        A_m = 1 + 2 * (3 * P_m) ** 2 if m == 2 else 1 + 4 * (P_m ** 2)
        if m == 2:
            assert A_m % 24 == 19
        for p in S_m:
            assert A_m % p == 1
            assert legendre_symbol(A_m, p) == 1
        log_D_upper = math.log(4 * A_m)
        mahler = n * math.log(m)
        assert log_D_upper < mahler, f"Countermodel exceeded Mahler bound at m={m}"
        print(
            f"  m={m}: |S_m|={len(S_m):4d}, log(4*A_m)/n={log_D_upper/n:.4f} < log(m)={math.log(m):.4f} "
            f"(margin {mahler/log_D_upper:.2f}x)"
        )


def verify_weil_constants():
    print("[2] Extremal Weil explicit-formula constants:")
    for m in range(2, 9):
        h = 0.5 * math.log((m + 1) / m)
        c_pd = 2.0 * math.sinh(h / 2.0) / ((m * (m + 1)) ** 0.25)
        c_gen = 2.0 * c_pd
        assert c_gen < math.log(m)
        if m == 2:
            assert abs(c_pd - 0.1297566) < 1e-6
            assert abs(c_gen - 0.2595133) < 1e-6
        print(
            f"  m={m}: c_opt^PD={c_pd:.6f}, 2*c_opt^PD={c_gen:.6f} < log(m)={math.log(m):.6f} "
            f"(PD gap {math.log(m)/c_pd:.2f}x)"
        )


def verify_band2_inflation():
    print("[3] Band-2 prime-power inflation for odd s0 in [7..99], k=0..4:")
    count_seeds = 0
    for s0 in range(7, 100, 2):
        n0 = s0 * s0
        w_p = None
        for p in primerange(n0 // 3 + 1, n0 // 2 + 1):
            if p >= 5:
                ok, _ = check_band2_witness(n0, p)
                if ok:
                    w_p = p
                    break
        assert w_p is not None, f"No e=1 Band-2 witness for s0={s0}"
        for k in range(5):
            sk = s0 * (w_p ** k)
            ok, ek = check_band2_witness(sk * sk, w_p)
            assert ok and ek == 1 + 2 * k
        count_seeds += 1
    print(f"  PASS: {count_seeds} odd seeds inflated cleanly through k=4.")


def verify_non_wieferich_parity():
    print("[4] Universal non-Wieferich odd-valuation parity of C_n = (2^n+1)/3:")
    checked_primes = 0
    # Full factorization for odd s in [3, 5, 7, 9, 11, 13]
    for s in [3, 5, 7, 9, 11, 13]:
        n = s * s
        Cn = (pow(2, n) + 1) // 3
        fac = factorint(Cn)
        for ell, v in fac.items():
            if ell == 3:
                assert v % 2 == 0, f"v_3(C_{n}) should be even, got {v}"
            else:
                val_w = 0
                mod = ell
                while pow(2, ell - 1, mod) == 1:
                    val_w += 1
                    mod *= ell
                assert v % 2 == val_w % 2, f"Parity mismatch at n={n}, ell={ell}: v={v}, val_w={val_w}"
                checked_primes += 1
    # Direct p-adic valuation check for ramified primes ell | s with ell | C_{s^2}
    ramified_hits = 0
    for ell in primerange(5, 500):
        ord2 = n_order(2, ell)
        if ord2 % 2 == 0 and (ord2 // 2) % 2 == 1:
            r = ord2 // 2
            # Take s = r * ell so ell | s and r | s^2
            s = r * ell
            n = s * s
            # Compute v_ell(2^n + 1) directly via modular arithmetic
            v = 0
            mod = ell
            while (pow(2, n, mod) + 1) % mod == 0:
                v += 1
                mod *= ell
            val_w = 0
            mod = ell
            while pow(2, ell - 1, mod) == 1:
                val_w += 1
                mod *= ell
            assert v == val_w + 2 and v % 2 == val_w % 2
            ramified_hits += 1
    print(
        f"  PASS: verified {checked_primes} factored prime valuations and "
        f"{ramified_hits} ramified (ell | s) instances."
    )


def verify_zero_witness_primes_and_e1_counterexamples():
    print("[5] Zero-witness Band-2 primes p <= 2000 and e=1 counterexamples s <= 500:")
    zero_wit = []
    for p in primerange(5, 2001):
        ord2 = n_order(2, p)
        odd_sq = {(s * s) % ord2 for s in range(1, 2 * ord2, 2)}
        if not any(
            (3 * (pow(2, r, p) + 1)) % p != 0
            and legendre_symbol((3 * (pow(2, r, p) + 1)) % p, p) == -1
            for r in odd_sq
        ):
            zero_wit.append((p, ord2))
    assert zero_wit == [(5, 4), (17, 8), (1613, 52)], f"Unexpected zero-witness list: {zero_wit}"
    print(f"  PASS: exact zero-witness primes p <= 2000 are {zero_wit}.")

    e1_ce = []
    for s in range(3, 501, 2):
        n = s * s
        if not any(
            p >= 5
            and (3 * (pow(2, n, p) + 1)) % p != 0
            and legendre_symbol((3 * (pow(2, n, p) + 1)) % p, p) == -1
            for p in primerange(n // 3 + 1, n // 2 + 1)
        ):
            e1_ce.append(s)
    assert e1_ce == [3, 5], f"Unexpected e=1 counterexamples: {e1_ce}"
    print(f"  PASS: exact e=1 Band-2 counterexamples for odd 3 <= s <= 500 are s = {e1_ce}.")


def verify_six_band_collision_immunity():
    print("[6] Six-band cyclotomic collision immunity (ord_q(p) + ord_{q^2}(p) >= 6):")
    pairs = 0
    for q in primerange(5, 200):
        q2 = q * q
        for p in primerange(2, q2 + 1):
            if p == q:
                continue
            k1 = n_order(p, q)
            k2 = n_order(p, q2)
            assert k1 + k2 >= 6, f"Violation at q={q}, p={p}: k1={k1}, k2={k2}"
            pairs += 1
    print(f"  PASS: verified {pairs} prime pairs (q, p) with 5 <= q < 200, p <= q^2, p != q.")


if __name__ == "__main__":
    verify_multiband_countermodel()
    verify_weil_constants()
    verify_band2_inflation()
    verify_non_wieferich_parity()
    verify_zero_witness_primes_and_e1_counterexamples()
    verify_six_band_collision_immunity()
    print("\nALL CHECKS PASSED.")
