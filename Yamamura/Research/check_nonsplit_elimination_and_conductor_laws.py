#!/usr/bin/env python3
"""Independent exact arithmetic verification for:
1. Theorem 1: Universal elimination of nonsplit below-degree collisions on prime squares n = q^2.
2. Theorem 2: General capacity-splitting obstruction on odd squares n = s^2 >= 25.
3. Theorem 3: Conductor-level Band-m 2-adic quartile law for T_q^(m) = Res(Phi_q, K_tilde_m).
"""

import math
from sympy import GF, Poly, Symbol, cyclotomic_poly, gcd, n_order, primerange, resultant


def leading_digit(n: int, p: int) -> tuple[int, int]:
    e = 0
    pe = 1
    while pe * p <= n:
        pe *= p
        e += 1
    return e, n // pe


def powmod_poly(base: Poly, exp: int, modp: Poly, domain) -> Poly:
    x = base.gen
    res = Poly(1, x, domain=domain)
    b = base % modp
    while exp > 0:
        if exp & 1:
            res = (res * b) % modp
        b = (b * b) % modp
        exp >>= 1
    return res


def verify_theorem1() -> None:
    print("Verifying Theorem 1 (5 <= q < 500, all primes p <= q^2)...")
    nonsplit_checked = 0
    split_candidates = []
    for q in primerange(5, 500):
        n = q * q
        for p in primerange(3, n + 1):
            if p == q:
                continue
            f1 = n_order(p, q)
            if f1 % 2 == 0:
                continue
            f2 = n_order(p, n)
            _, m = leading_digit(n, p)
            cap = min(p - 2, n // p - 1)
            assert m - 1 <= cap <= q - 2, f"Capacity bound failed at q={q}, p={p}"
            if f2 != f1:
                # Nonsplit between Q(zeta_q) and Q(zeta_{q^2})
                assert f2 == q * f1
                assert f1 + f2 > cap >= m - 1
                nonsplit_checked += 1
            else:
                # Split below degree
                if 2 * f1 <= m - 1:
                    assert p >= 11 and m >= 7 and p < n / 7
                    assert pow(p, f1, n) == 1
                    assert p**f1 >= 2 * n + 1
                    split_candidates.append((q, p, f1, m))

    # Check whether any of the arithmetic split candidates actually give a common root in K_m(X) mod p
    x = Symbol("x")
    actual_collisions = 0
    for q, p, f1, m in split_candidates:
        dom = GF(p)
        Km = Poly(sum(pow(t, -1, p) * x ** (t - 1) for t in range(1, m + 1)), x, domain=dom)
        xq = powmod_poly(Poly(x, x, domain=dom), q, Km, dom)
        xq2 = powmod_poly(xq, q, Km, dom)
        g1 = gcd(Km, xq - Poly(1, x, domain=dom))
        g2_all = gcd(Km, xq2 - Poly(1, x, domain=dom))
        if g1.degree() > 0 and g2_all.degree() > g1.degree():
            actual_collisions += 1

    assert actual_collisions == 0, f"Unexpected split collision found: {actual_collisions}"
    print(
        f"  PASS: {nonsplit_checked} nonsplit odd-order pairs excluded; "
        f"{len(split_candidates)} arithmetic split candidates, {actual_collisions} actual K_m collisions."
    )


def verify_theorem2() -> None:
    print("Verifying Theorem 2 (general odd squares 5 <= s <= 200 and Q3 composite squares)...")
    checked = 0
    for s in range(5, 201, 2):
        n = s * s
        for p in primerange(3, n + 1):
            if n % p == 0:
                continue
            _, m = leading_digit(n, p)
            cap = min(p - 2, n // p - 1)
            assert m - 1 <= cap <= s - 2
            checked += 1

    # Explicit Q3 composite squares: 21^2 = 441, 57^2 = 3249, 115^2 = 13225
    for s, q in [(21, 3), (57, 3), (115, 5)]:
        n = s * s
        k = n.bit_length() - 1
        assert 3 * (2 ** (k - 1)) <= n * 2 < 7 * (2 ** (k - 1)), f"{n} not in Q3"
        for p in primerange(3, n + 1):
            if n % p == 0:
                continue
            f1 = n_order(p, q)
            f2 = n_order(p, q * q)
            if f1 % 2 == 1 and f2 == q * f1:
                _, m = leading_digit(n, p)
                if f1 + f2 <= m - 1:
                    assert (q + 1) * f1 <= s - 2

    print(f"  PASS: {checked} general capacity checks passed; Q3 composite square checks passed.")


def quartile_of(m: int) -> int:
    if m == 2:
        return 1
    if m == 3:
        return 4
    k = m.bit_length() - 1
    return (m - 2**k) // (2 ** (k - 2)) + 1


def verify_theorem3() -> None:
    print("Verifying Theorem 3 (conductor-level Band-m 2-adic quartile law)...")
    x = Symbol("x")
    expected_mod8 = {1: 3, 2: 7, 3: 1, 4: 5}
    checks = 0
    for m in range(2, 33):
        Dm = math.lcm(*range(1, m + 1))
        K_tilde = sum((Dm // t) * x ** (t - 1) for t in range(1, m + 1))
        exp_r = expected_mod8[quartile_of(m)]
        for q in primerange(5, 32):
            phi_q = cyclotomic_poly(q, x)
            T = abs(int(resultant(phi_q, K_tilde, x)))
            assert T % 8 == exp_r, f"Failed at q={q}, m={m}: {T%8} != {exp_r}"
            checks += 1

    # Exact full R_q congruence checks at n = 25 (q = 5) and n = 49 (q = 7)
    for q in [5, 7]:
        n = q * q
        Dn = math.lcm(*range(1, n + 1))
        A = Dn + sum((Dn // j) * x**j for j in range(1, n + 1))
        phi_q = cyclotomic_poly(q, x)
        Rq = abs(int(resultant(phi_q, A, x)))
        for p in primerange(3, n + 1):
            if p == q:
                continue
            _, m = leading_digit(n, p)
            if m == 1:
                assert pow(Rq, (p - 1) // 2, p) in (0, 1)
            else:
                Dm = math.lcm(*range(1, m + 1))
                K_tilde = sum((Dm // t) * x ** (t - 1) for t in range(1, m + 1))
                Tq = abs(int(resultant(phi_q, K_tilde, x)))
                assert pow(Rq, (p - 1) // 2, p) == pow(Tq, (p - 1) // 2, p)

    print(f"  PASS: {checks} mod-8 quartile checks passed; exact R_q Legendres verified at n=25, 49.")


if __name__ == "__main__":
    verify_theorem1()
    verify_theorem2()
    verify_theorem3()
    print("ALL CHECKS PASSED.")
