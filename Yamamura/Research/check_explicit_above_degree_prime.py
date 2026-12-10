#!/usr/bin/env python3
"""Standard-library replay of full discriminant valuation-one certificates."""
from math import gcd as integer_gcd, isqrt, lcm
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256

N = 441


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def rem(a, b, p):
    a = trim(a[:])
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        d = len(a)-len(b)
        c = a[-1]*inv % p
        for i, z in enumerate(b):
            a[i+d] = (a[i+d]-c*z) % p
        trim(a)
    return a


def gcd(a, b, p):
    while b:
        a, b = b, rem(a, b, p)
    inv = pow(a[-1], -1, p)
    return [z*inv % p for z in a]


def poly_eval(a, x, m):
    v = 0
    for c in reversed(a):
        v = (v*x+c) % m
    return v


def geom(n):
    return [1]*n


def bareiss(A):
    A = [row[:] for row in A]
    sign, d = 1, 1
    for i in range(len(A)-1):
        k = next((j for j in range(i, len(A)) if A[j][i]), None)
        if k is None:
            return 0
        if k != i:
            A[i], A[k] = A[k], A[i]
            sign = -sign
        for j in range(i+1, len(A)):
            for k in range(i+1, len(A)):
                A[j][k], r = divmod(A[i][i]*A[j][k]-A[j][i]*A[i][k], d)
                assert r == 0
            A[j][i] = 0
        d = A[i][i]
    return sign*A[-1][-1]


def exact_primitive_prime_power_norm(q, d):
    L = lcm(*range(1, N+1))
    a = [0]*d
    a[0] = L
    for i in range(1, N+1):
        a[i % d] += L//i
    e = d-d//q
    # Product by the cleared harmonic element on the monic cyclotomic basis.
    # X^(e+j) = -sum_{k=0}^{q-2} X^(kd/q+j), 0 <= j < d/q.
    def col(j):
        b = [a[(i-j) % d] for i in range(d)]
        return [b[i]-b[e+i % (d//q)] for i in range(e)]
    C = [col(j) for j in range(e)]
    return bareiss(list(map(list, zip(*C)))), L


def check(p, y, r, expected, conductor, q):
    assert p > N and all(p % d for d in range(2, isqrt(p)+1))
    m = p*p
    a = [1]+[pow(i, -1, m) for i in range(1, N+1)]
    assert gcd([c % p for c in a], geom(N), p) == [(-y) % p, 1]
    assert pow(y, conductor, p) == 1 and pow(y, conductor//q, p) != 1
    assert r == pow(y, p, m) and r % p == y
    assert pow(r, N, m) == 1 and (r-1) % p
    assert poly_eval(geom(N), r, m) == 0
    quotient = [0]*(N-1)
    v = 0
    for j in range(N-1, 0, -1):
        v = (v*r+1) % m
        quotient[j-1] = v
    assert (1+r*v) % m == 0
    # Verify G=(X-r)Q coefficient by coefficient independently of the gcd above.
    rebuilt = [(-r*quotient[0]) % m] + [
        (quotient[j-1]-r*quotient[j]) % m for j in range(1, N-1)
    ] + [quotient[-1]]
    assert rebuilt == geom(N)
    assert gcd([c % p for c in a], [c % p for c in quotient], p) == [1]
    a0 = poly_eval(a, r, m)
    assert a0 == expected and a0 % p == 0 and a0 != 0
    whole, L = exact_primitive_prime_power_norm(q, conductor)
    assert L % p and whole % p == 0 and whole % m
    print("full valuation one:", (N,p,conductor,y,r,a0,a0//p),
          "integer norm mod p²:", whole % m)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--norm49", type=Path,
                        help="write R49/491 in hexadecimal for the prime audit")
    args = parser.parse_args()
    check(761671, 13397, 480455225158, 215625251745, 7, 7)
    check(491, 176, 73335, 14239, 49, 7)
    a, L = exact_primitive_prime_power_norm(7, 7)
    b, M = exact_primitive_prime_power_norm(7, 49)
    assert L == M and a > 0 and b > 0
    assert integer_gcd(a, b) == integer_gcd(a, L) == integer_gcd(b, L) == 1
    assert integer_gcd(pow(2, lcm(*range(1, 31)), a)-1, a) == 1
    assert integer_gcd(pow(2, lcm(*range(1, 32)), a)-1, a) == 761671
    c, r = divmod(b, 491)
    assert r == 0 and c % 491 and c % 3 == 2 and c % 2 == 1
    data = hex(c)[2:].encode()
    print("coprime exact norms", a.bit_length(), b.bit_length(),
          "sha256(hex(R49/491))", sha256(data).hexdigest())
    if args.norm49:
        args.norm49.write_bytes(data)


if __name__ == "__main__":
    main()
