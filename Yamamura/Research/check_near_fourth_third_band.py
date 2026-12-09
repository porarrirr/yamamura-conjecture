#!/usr/bin/env python3
"""Exact comparisons for the near-fourth, third-band character."""
from math import isqrt


def prime(p):
    return p >= 3 and p % 2 and all(p % k for k in range(3, isqrt(p) + 1, 2))


def euler(a, p):
    u = pow(a % p, (p - 1) // 2, p)
    assert u in (0, 1, p - 1)
    return -1 if u == p - 1 else u


def trace_integer(k):
    a, b = 2, -3
    for _ in range(k):
        a, b = b, -3*b - 12*a
    return a


def offset_formula(n, p):
    r = 4*p - n
    chi = euler(-39, p)
    assert 3*p < n < 4*p and r >= 3 and r % 2 and chi
    if chi == 1:
        if r == 3:
            return 1, 1
        k = r - 4
        B = 2**k + 6**k - trace_integer(k)
    else:
        k = r + 4
        B = 6**k + 3**8*2**k - 3**4*trace_integer(k)
    residue = 2 * (B % p) * pow(11*pow(6, k, p) % p, -1, p) % p
    return residue, euler(33*B, p)


def full_exponent(n, p):
    c = 3*pow(2, -1, p) % p
    def mul(A, B):
        return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) % p
                     for i in range(2) for j in range(2))
    A = (0, -3 % p, 1, -c % p)
    B = (1, 0, 0, 1)
    e = n
    while e:
        if e & 1:
            B = mul(B, A)
        A = mul(A, A)
        e //= 2
    return (pow(3, n, p) - B[0] - B[3] + 1) * pow((1+c+3) % p, -1, p) % p


def verify(n, p):
    want = full_exponent(n, p)
    residue, symbol = offset_formula(n, p)
    assert residue == want and symbol == euler(want, p), (n, p, residue, want)
    if 4*p-n == 3:
        assert symbol == (1 if euler(-39, p) == 1 else euler(5599, p))
    return euler(-39, p)


def verify_large_certificate():
    # Independent recursive Lucas check. Smaller factors use trial division;
    # the modular powering below is Python's, not the Lean evaluation code.
    from math import prod
    p = 8920298079412249256614381756389001995296440321
    certs = [
        (10223, 5, ((2, 1), (19, 1), (269, 1))),
        (1473221, 2, ((2, 2), (5, 1), (7, 1), (17, 1), (619, 1))),
        (8101, 6, ((2, 2), (3, 4), (5, 2))),
        (177752143, 3, ((2, 1), (3, 2), (23, 1), (53, 1), (8101, 1))),
        (42660514321, 7, ((2, 4), (3, 1), (5, 1), (177752143, 1))),
        (p, 23, ((2, 74), (3, 1), (5, 1), (7, 2), (10223, 1),
                 (1473221, 1), (42660514321, 1))),
    ]
    certified = {2} | {q for q in range(3, 1000) if prime(q)}
    for q, a, factors in certs:
        assert all(f in certified for f, _ in factors)
        assert prod(f**e for f, e in factors) == q - 1
        assert pow(a, q - 1, q) == 1
        assert all(pow(a, (q - 1)//f, q) != 1 for f, _ in factors)
        certified.add(q)
    n = 188894659314785808547841**2
    assert 6*2**154 <= 4*n < 7*2**154
    assert 4*p - n == 3 and euler(-39, p) == euler(5599, p) == -1
    assert verify(n, p) == -1 and offset_formula(n, p)[1] == -1
    assert offset_formula(225, 61) == (0, 0) and full_exponent(225, 61) == 0
    return len(certs)


if __name__ == "__main__":
    observed = {1: 0, -1: 0}
    edge = {1: 0, -1: 0}
    for q in range(5, 402, 2):
        n = q*q
        for p in range(n//4 + 1, min(n//3 + 1, n//4 + 120)):
            if not prime(p) or p in (3, 11, 13) or n >= p*p or n == 3*p:
                continue
            chi = verify(n,p)
            observed[chi] += 1
            edge[chi] += (4*p-n == 3)
    block = 0
    for q in range(7095, 7663, 2):
        n = q*q
        for p in range(n//4 + 1, n//3 + 1):
            if prime(p) and euler(full_exponent(n,p),p) == -1:
                verify(n,p)
                block += 1
                break
        else:
            raise AssertionError(q)
    assert block == 284 and min(observed.values()) > 0 and min(edge.values()) > 0
    print("split/nonsplit checks", observed, "r=3 checks", edge, "hard block", block)
    print("recursive Lucas checks", verify_large_certificate(), "large witness and singular control OK")
