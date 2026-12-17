"""Exact third-band controls for varying powers of two. Python 3.12, SymPy 1.14."""

from math import isqrt, lcm

from sympy import isprime, primerange
from sympy.ntheory.modular import crt


def trace(n, p):
    """Power of x in (Z/p)[x]/(x^2 + 3x + 12), without reducing n."""
    a, b = 1, 0
    for bit in bin(n)[2:]:
        a, b = (a*a - 12*b*b) % p, (2*a*b - 3*b*b) % p
        if bit == "1":
            a, b = -12*b % p, (a - 3*b) % p
    return (2*a - 3*b) % p


def third_prime(h):
    start, step = map(int, crt([2*h, 9, 5, 11, 13], [h - 1, 4, 2, 2, 2]))
    p = next(p for p in range(start, 2**64, step) if isprime(p))
    assert p > 13 and all(pow(a, p//2, p) == p - 1 for a in (-39, 12, 55))
    assert p % (2*h) == h - 1 and p % 9 == 4
    return p


def local_period(q):
    return lcm(q, *(q**j - 1 for j in range(1, q)))


def check(k, bound):
    h = 2**k
    p = third_prime(h)
    assert p > bound
    d = (p*p - 1)//2
    primes = list(primerange(3, bound+1))
    period = lcm(d, *(local_period(q) for q in primes))
    assert period % h == 0 and (period//h) % 2 == 1
    # Two close roots in one common third band and strict dyadic quarter.
    e = max(2, (2*period.bit_length()+16)//(p.bit_length()-1))
    while True:
        power = p**e
        j = (3*power).bit_length() - 1
        lower = max(3*power, 3 << (j-1))
        upper = min(4*power, 7 << (j-2))
        first = isqrt(lower) + 1
        if (first + period)**2 < upper:
            break
        e += 1
    for odd in (1, 0):
        m = first + (1 + odd*(period//2) - first) % period
        n = m*m
        assert n >> (n.bit_length() - 3) == 6 and 3*power < n < 4*power
        assert m % 2 and (n-1) % d == 0 and ((n-1)//d) % 2 == odd
        assert (n-1) % (2*h) == odd*h
        for q in primes:
            assert n % q == 1
            assert all(n % (q**i-1) == 1 for i in range(1, q))
        assert 3*(pow(2, n, p)+1) % p == 9
        value = 11*(pow(6, n, p)+pow(2, n, p)-trace(n, p)) % p
        assert value == (55 if odd else 121)
        assert pow(value, p//2, p) == (p-1 if odd else 1)
    print(k, bound, len(primes), p, e, n.bit_length())


if __name__ == "__main__":
    for pair in ((8, 13), (12, 23), (20, 31), (28, 43), (36, 53), (40, 61)):
        check(*pair)
