#!/usr/bin/env python3
"""Exact replay; no external dependencies or floating-point arithmetic."""
from math import isqrt, lcm


def primes(y):
    return [p for p in range(2, y + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def modulus(y, b):
    M = 2
    for p in primes(y):
        if p == 2:
            continue
        M = lcm(M, p)
        for j in range(1, min(b - 1, p - 2) + 1):
            M = lcm(M, p**j - 1)
    return M


def hard_square(M):
    h = (16*M - 1).bit_length()
    lo = isqrt(3*2**(2*h - 1) - 1) + 1
    hi = isqrt(7*2**(2*h - 2) - 1)
    s = lo + (1-lo) % M
    assert lo <= s <= hi and s % 2 == 1
    n = s*s
    assert 3*2**(2*h-1) <= n < 7*2**(2*h-2)
    assert n < (43*M)**2
    return n


def leading(n, p):
    lo, hi = 0, n.bit_length()
    while hi-lo > 1:
        k = (hi+lo)//2
        if p**k <= n:
            lo = k
        else:
            hi = k
    q = p**lo
    assert q <= n < p*q
    return lo, n//q


def geometric(n, p, m):
    # Independent full-exponent binary remainder modulo monic H_m.
    d = m-1
    if d == 0:
        return []
    H = [m*pow(i, -1, p) % p for i in range(1, m+1)]
    assert H[-1] == 1
    one = [1] + [0]*(d-1)
    X = [-H[0] % p] if d == 1 else [0, 1]+[0]*(d-2)

    def mul(a, b):
        c = [0]*(2*d-1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                c[i+j] = (c[i+j]+ai*bj) % p
        for k in range(2*d-2, d-1, -1):
            for j in range(d):
                c[k-d+j] = (c[k-d+j]-c[k]*H[j]) % p
        return c[:d]

    def add(a, b):
        return [(u+v) % p for u, v in zip(a,b)]

    a, g = one, [0]*d
    for bit in bin(n)[2:]:
        g, a = add(g, mul(a,g)), mul(a,a)
        if bit == '1':
            g, a = add(g,a), mul(a,X)
    return g


def main():
    count = second = band2 = allm = 0
    for z in (3, 5, 7, 11, 13):
        y = z**3
        M = lcm(modulus(z,z-1), modulus(y,2))
        n = hard_square(M)
        assert n > y and n.bit_length() < 24*z**3
        local_count = 0
        for p in primes(z):
            if p == 2:
                continue
            e,m = leading(n,p)
            assert e >= 1 and n % p == 1
            assert geometric(n,p,m) == ([1]+[0]*(m-2) if m>1 else [])
            count += 1
            local_count += 1
            # Test every leading-digit polynomial, even when it is not the actual digit.
            for k in range(2,p):
                assert geometric(n,p,k) == [1]+[0]*(k-2)
                allm += 1
        for p in primes(y):
            if p < 5:
                continue
            assert n % (p-1) == 1 and n % p == 1
            assert 3*(pow(2,n,p)+1) % p == 9 % p
            second += 1
            if leading(n,p)[1] == 2:
                band2 += 1
        print(f'z={z}, y={y}, degree_bits={n.bit_length()}, all_band_primes={local_count}')
    print(f'PASS: {count} actual odd-prime bands; {allm} all-digit remainders; '
          f'{second} exact seed residues ({band2} actual band-two pairs)')


if __name__ == '__main__':
    main()
