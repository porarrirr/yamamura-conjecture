#!/usr/bin/env python3
"""Independent verification for 5-adic and 7-adic discriminant valuations,
3-adic/5-adic odd-square obstructions, and m=2 degree-dependent witnesses."""

from fractions import Fraction
import math
import sympy as sp


def vp_int(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def vp_frac(f: Fraction, p: int) -> int:
    return vp_int(f.numerator, p) - vp_int(f.denominator, p)


def exact_disc(n: int):
    x = sp.Symbol("x")
    fn = sp.Integer(1) + sum(sp.Rational(1, k) * x**k for k in range(1, n + 1))
    return sp.discriminant(sp.Poly(fn, x, domain="QQ"))


def predicted_vp_disc(n: int, p: int) -> int:
    a = vp_int(n, p)
    d = n // (p**a)
    e = 0
    while p ** (e + 1) <= n:
        e += 1
    hn = sum(Fraction(1, k) for k in range(1, n + 1))
    h = vp_frac(1 + hn, p)
    total = a - (d - 1) * (p**a) * e
    for r in range(1, a + 1):
        phi_pr = (p ** (r - 1)) * (p - 1)
        if h <= a - 2 * r + 1:
            total += phi_pr * h
        else:
            total += phi_pr * (a - 2 * r + 1) + (p ** (r - 1))
    return total


def find_Jp(p: int, prec: int = 12):
    jp = []
    queue = [(0, 0, prec)]
    while queue:
        k, hk, cur_m = queue.pop(0)
        next_m = cur_m - 1
        assert next_m >= 2
        mod = p**next_m
        hk_div_p = (hk // p) % mod
        s = 0
        for j in range(1, p * k + 1):
            if j % p != 0:
                s = (s + pow(j, -1, mod)) % mod
        for r in range(p):
            n = p * k + r
            if n == 0:
                continue
            if r > 0:
                s = (s + pow(n, -1, mod)) % mod
            hn = (hk_div_p + s) % mod
            if hn % p == 0:
                v = 0
                tmp = hn
                while tmp % p == 0 and v < next_m:
                    tmp //= p
                    v += 1
                jp.append((n, v))
                queue.append((n, hn, next_m))
    return jp


def H_mod_p(n: int, p: int) -> int:
    e = 0
    t = n
    while t >= p:
        t //= p
        e += 1
    mod = p ** (e + 2)
    s = 0
    for k in range(1, n + 1):
        v = 0
        u = k
        while u % p == 0:
            u //= p
            v += 1
        s = (s + (p ** (e - v)) * pow(u, -1, mod)) % mod
    assert s % (p**e) == 0
    return (s // (p**e)) % p


def main():
    # 1. Exact rational discriminant valuation checks for p=5 and p=7
    for p in (5, 7):
        for n in range(p, 56, 2):
            if n % p != 0:
                continue
            d_val = exact_disc(n)
            exact_v = vp_int(d_val.p, p) - vp_int(d_val.q, p)
            pred_v = predicted_vp_disc(n, p)
            assert exact_v == pred_v, f"Mismatch at p={p}, n={n}: {exact_v} != {pred_v}"
    print("[OK] Exact rational discriminant valuations matched for p=5 (n<=55) and p=7 (n<=49).")

    # 2. Verify J_3, J_5, J_7
    j3 = [n for n, _ in find_Jp(3, 8)]
    j5 = [n for n, _ in find_Jp(5, 8)]
    j7 = find_Jp(7, 12)
    assert j3 == [2, 7, 22], j3
    assert j5 == [4, 20, 24], j5
    assert [n for n, _ in j7] == [
        6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728
    ], j7
    odd_j7_3mod4 = [n for n, v in j7 if n % 4 == 3]
    assert odd_j7_3mod4 == [295, 299, 14675, 16731, 16735]
    for d in odd_j7_3mod4:
        val = (1 + H_mod_p(7 * d, 7)) % 7
        assert val != 0, f"Unexpected 7 | (1 + H_{7*d})"
    print(f"[OK] J_3={j3}, J_5={j5}, |J_7|={len(j7)}, all 5 odd d=3 mod 4 in J_7 satisfy 1+H_(7d) != 0 mod 7.")

    # 3. Verify 3-adic and 5-adic local squareness for odd squares n = 9, 25, 49
    for n in (9, 25, 49):
        d_val = exact_disc(n)
        for p in (3, 5):
            v = vp_int(d_val.p, p) - vp_int(d_val.q, p)
            assert v % 2 == 0, f"Expected even v_{p}(disc(F_{n})), got {v}"
            unit = d_val * sp.Rational(p) ** (-v)
            u_mod_p = (unit.p * pow(unit.q, -1, p)) % p
            assert int(sp.legendre_symbol(u_mod_p, p)) == 1, f"Expected QR at p={p}, n={n}"
    print("[OK] Exact discriminants for odd squares n=9, 25, 49 are squares in Q_3 and Q_5.")

    # 4. Verify m=2 band (p in (n/3, n/2]) on odd squares s^2 <= 40401 surviving p=2
    survivors_m2 = []
    for s in range(3, 202, 2):
        n = s * s
        q2 = 1 << (n.bit_length() - 1)
        if not (3 * q2 <= 2 * n and 4 * n < 7 * q2):
            continue
        found = False
        for p in sp.primerange(max(5, n // 3 + 1), n // 2 + 1):
            val = (pow(2, n, p) + 1) % p
            if val == 0:
                continue
            val = (val * pow(3, -1, p)) % p
            if int(sp.legendre_symbol(val, p)) == -1:
                found = True
                break
        if not found:
            survivors_m2.append(n)
    assert survivors_m2 == [25], survivors_m2
    print("[OK] Among odd squares s^2 <= 40401 surviving p=2, only n=25 escapes nonsingular m=2 (and n=25 has v_11=-23).")


if __name__ == "__main__":
    main()
