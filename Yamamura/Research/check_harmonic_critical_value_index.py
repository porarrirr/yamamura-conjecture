"""Exact split-prime check of the harmonic critical-value index obstruction.

No third-party dependencies. This verifies the finite certificate, not the
uniform theorem. Run with Python 3.8 or later.
"""
from math import gcd, isqrt


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def main():
    n, p, r = 441, 434827, 191921
    assert n == 21**2 and 384 <= n < 448
    assert is_prime(p) and p > n
    assert pow(r, n, p) == 1
    assert pow(r, n // 3, p) == 327585
    assert pow(r, n // 7, p) == 96628
    assert pow(r, n // 3, p) != 1 and pow(r, n // 7, p) != 1
    mod = p*p
    c = ((pow(r, n, mod)-1)//p) * pow(n*pow(r, n-1, p), -1, p) % p
    lift = (r-p*c) % mod
    assert lift == 44996524708 and pow(lift, n, mod) == 1
    inv = [0]+[pow(i, -1, mod) for i in range(1, n+1)]
    values = []
    z = 1
    for j in range(1, n):
        z = z*lift % mod
        a = 0
        for k in range(n, 0, -1):
            a = (a+inv[k])*z % mod
        values.append((j, (1+a) % mod))
    assert len({v % p for _, v in values}) == n-1
    zeros = [(j, v) for j, v in values if v % p == 0]
    assert zeros == [(2, 131743014806)]
    j, v = zeros[0]
    assert n//gcd(j, n) == n and v == p*302978 and v % mod != 0
    print("PASS: n=441, p=434827, 440 distinct values; unique valuation-one zero of order 441")


if __name__ == "__main__":
    main()
