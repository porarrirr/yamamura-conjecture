"""Finite controls for the complementary 858 sign and the paper family."""

from math import isqrt
from check_band3_inert import norm_seed, q3, resultant, sign


def primes(limit):
    keep = bytearray([1])*limit
    for i in range(2, isqrt(limit - 1) + 1):
        if keep[i]:
            keep[i*i:limit:i] = bytes(len(range(i*i, limit, i)))
    return (p for p in range(17, limit) if keep[p])


def main():
    total = hard = 0
    for p in primes(10**6):
        if p % 20 != 11:
            continue
        d = (p-1)//10
        if pow(3, d, p) != 1 or sign(13, p) != 1 or sign(22, p) != 1:
            continue
        u = pow(3, (d+1)//2, p)
        assert u*u % p == 3 and sign(u, p) == 1
        assert sign(11*(4+u), p) == sign(11*(4-u), p)
        if sign(11*(4+u), p) != -1:
            continue
        m = 19*d
        n = m*m
        assert m % 2 == 1 and 3*p*p <= n < 4*p*p
        assert pow(3, n, p) == 1 and sign(858, p) == 1
        assert sign(norm_seed(n, p), p) == -1
        assert sign(resultant(n, p), p) == -1
        total += 1
        hard += q3(n)
    assert (total, hard) == (124, 41)
    print("selected primes > 13 below 10^6:", total, "strict Q3:", hard)
    # A silent norm sign is possible if the extra condition fails.
    p, n = 541, 524385**2
    assert 3*p**4 <= n < 4*p**4 and pow(3, n, p) == 1
    assert sign(norm_seed(n, p), p) == sign(858, p) == -1
    assert resultant(n, p) == 0
    # The 858 condition is sufficient, not necessary.
    p, n = 525913, 1289**2
    assert 3*p <= n < 4*p and pow(3, n, p) == 1
    assert sign(norm_seed(n, p), p) == sign(858, p) == -1
    assert sign(resultant(n, p), p) == -1
    print("equal negative signs with zero and without zero: OK")


if __name__ == "__main__":
    main()
