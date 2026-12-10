#!/usr/bin/env python3
"""Independent verification of the universal degree-dependent band reduction."""

import math
import sympy as sp
from sympy import Poly, ZZ, cyclotomic_poly, resultant


def in_q3(n: int) -> bool:
    k = n.bit_length() - 1
    return (3 << (k - 1)) <= n < (7 << (k - 2))


def verify_full_band_congruence(n: int) -> None:
    X = sp.Symbol("X")
    D = 1
    for j in range(1, n + 1):
        D = math.lcm(D, j)
    coeffs = [D // j for j in range(n, 0, -1)] + [D]
    A = Poly(coeffs, X, domain=ZZ)
    P = 1
    for d in sp.divisors(n):
        if d > 1:
            P *= abs(int(resultant(Poly(cyclotomic_poly(d, X), X, domain=ZZ), A)))

    # Theorem 4 / Q3 check
    assert P % 8 == 1, f"Expected P_{n} == 1 mod 8, got {P % 8}"

    # Theorem 1 & 3: test every prime p <= n with p nmid n
    G = Poly([1] * n, X, domain=ZZ)
    for p in sp.primerange(3, n + 1):
        if n % p == 0:
            continue
        pw = 1
        while pw * p <= n:
            pw *= p
        m = n // pw
        L = 1
        for t in range(1, m + 1):
            L = math.lcm(L, t)
        K = Poly([L // t for t in range(m, 0, -1)], X, domain=ZZ)
        res_K = int(resultant(G, K))
        leg_lhs = sp.jacobi_symbol(P % p, p) if P % p != 0 else 0
        leg_rhs = sp.jacobi_symbol(res_K % p, p) if res_K % p != 0 else 0
        assert leg_lhs == leg_rhs, f"Mismatch at n={n}, p={p}"

        if p > n // 2:
            assert m == 1 and leg_lhs == 1, f"Expected square mod {p} in (n/2, n]"


def verify_divisible_band2_valuation(n: int, p: int) -> None:
    assert n / 3 < p <= n / 2 and n % p != 0
    M = (pow(2, n) + 1) // 3
    assert M % 8 == 3
    assert M % p == 0

    d = 1
    cur = (-2) % p
    while cur != 1:
        cur = (cur * (-2)) % p
        d += 1
    assert n % d == 0 and (p - 1) % d == 0

    p2 = p * p
    x = (-2) % p2
    for _ in range(4):
        fx = (pow(x, d, p2) - 1) % p2
        dfx = (d * pow(x, d - 1, p2)) % p2
        x = (x - fx * pow(dfx, -1, p2)) % p2
    assert pow(x, d, p2) == 1 and x % p == (-2) % p

    D_over_p = 1
    for j in range(1, n + 1):
        g = math.gcd(D_over_p, j if j % p != 0 else j // p)
        D_over_p *= (j if j % p != 0 else j // p) // g

    val = (p * D_over_p) % p2
    for j in range(1, n + 1):
        if j == p:
            term = D_over_p * pow(x, j, p2)
        elif j == 2 * p:
            term = (D_over_p * pow(2, -1, p2)) * pow(x, j, p2)
        else:
            inv_j = pow(j, -1, p)
            term = p * ((D_over_p * inv_j) % p) * pow(x, j, p2)
        val = (val + term) % p2

    assert val % p == 0
    assert val % p2 != 0, f"Expected v_p(A_n(omega_p)) = 1 at n={n}, p={p}"


def verify_p2_nonempty_and_coprime(max_s: int = 199) -> None:
    for s in range(5, max_s + 1, 2):
        n = s * s
        if not in_q3(n):
            continue
        M = (pow(2, n) + 1) // 3
        assert M % 8 == 3
        primes = list(sp.primerange(n // 3 + 1, n // 2 + 1))
        assert len(primes) >= 1
        assert all(n % p != 0 for p in primes)


def main() -> None:
    verify_full_band_congruence(25)
    verify_full_band_congruence(49)
    verify_divisible_band2_valuation(25, 11)
    verify_divisible_band2_valuation(6889, 2657)
    verify_p2_nonempty_and_coprime(199)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
