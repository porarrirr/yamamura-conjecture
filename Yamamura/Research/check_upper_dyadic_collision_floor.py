#!/usr/bin/env python3
"""Replay the early upper collision floor, not a bound on actual Δ."""

from math import isqrt
from time import monotonic

from flint import nmod_poly as Poly


def factor0(n):
    if n % 2 == 0:
        return 2
    return next((a for a in range(3, isqrt(n)+1, 2) if n % a == 0), n)


def sieve(n):
    t = bytearray(b"\1") * (n+1)
    t[0:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if t[p]:
            t[p*p::p] = b"\0" * ((n-p*p)//p+1)
    return [p for p in range(2, n+1) if t[p]]


def upper_mark(q):
    n = q*q
    u, v = 1, 1
    for p in sieve(n):
        power = p
        while power*p <= n:
            power *= p
        if p != 2:
            u = u*power % 8
        if p != q:
            v = v*power % q
    dneg = u in (1, 7)  # negative (5u, 2)_2
    cneg = (pow(v, (q-1)//2, q) == q-1) ^ (u % 4 == 3)
    assert v and u % 2
    return u, v, (dneg, cneg)


def higher_powers():
    """Every k≤8 branch with a nontrivial common-ideal marker."""
    vals = set()
    cases = [(1, (2, 3, 5, 6)), (-1, (1, 3, 5, 6, 7))]
    for sign, ks in cases:
        for k in ks:
            # If exponent>1, p∓1 divides 2k: otherwise ord_q(p)=1 or 2.
            for p in range(3, 2*k+2, 2):
                if factor0(p) != p or 2*k % (p-sign):
                    continue
                cap = p-2 if sign == 1 else (p-2)//2
                for f in range(3, cap+1, 2):
                    x = p**f-sign
                    if x % (2*k) == 0:
                        n = x//(2*k)
                        assert isqrt(n)**2 != n
                        vals.add(n)
    assert vals == {31, 57, 2801, 133, 16105, 1948717, 235794769, 183,
                    30941, 5229043, 883708281, 149346699503, 111, 157, 26521}


def full_gcd(q, p):
    n = q*q
    assert p > n
    x = Poly([0, 1], p)
    A = Poly([1]+[pow(j, -1, p) for j in range(1, n+1)], p)
    phi = Poly([int(j % q == 0) for j in range(n-q+1)], p)
    # Direct primitive test and independent whole-circle test.
    g = A.gcd(phi)
    whole = A.gcd(x.pow_mod(n, A)-1)
    assert g == whole.gcd(phi)
    return g


def main():
    start = monotonic()
    higher_powers()
    lists = {
        (False, True): [(3, 1), (1, -1), (5, -1)],
        (True, False): [(2, 1), (6, 1), (6, -1)],
        (True, True): [(5, 1), (3, -1), (7, -1)],
    }
    controls = ((7, 3, (False, False)), (79, 7, (True, False)),
                (167, 5, (False, False)), (223, 3, (False, False)),
                (239, 1, (True, True)), (463, 1, (True, True)),
                (647, 3, (False, True)), (887, 5, (False, True)))
    counts = [0, 0]
    for q,wantu,mark in controls:
        n = q*q
        M = 1 << (n.bit_length()-1)
        assert factor0(q) == q and q % 8 == 7 and 3*M < 2*n and 4*n < 7*M
        u,v,actual = upper_mark(q)
        assert (u,actual) == (wantu,mark)
        print(f"q={q}, u mod8={u}, L/q² mod q={v}, negative bits={actual}")
        for k,sgn in lists.get(mark, ()):
            p = 2*k*n+sgn
            d = factor0(p)
            if d != p:
                counts[0] += 1
                print("  composite", p, "divisor", d)
                continue
            assert full_gcd(q, p).degree() == 0
            counts[1] += 1
            print("  prime", p, "has no primitive upper contact")
    assert counts == [13, 2]
    print("All 15 early candidates eliminated across five marked controls.")
    print(f"Exact replay: {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
