"""Exact local certificates for one root in the strict-Q3 block K = 4096."""

from math import isqrt, lcm, prod


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def band(n, p):
    e = (n.bit_length() - 1) // p.bit_length()
    while p**(e+1) <= n:
        e += 1
    return e, divmod(n // p**(e-1), p)


def digits(p, t):
    # Evaluate the leading two denominator layers at -2 and at its lift.
    q = p*p
    y = pow(-2, p, q)
    lead = (y + y*y*pow(2, -1, q)) % q
    assert lead % p == 0
    z, total, partial = 1, 0, 0
    for j in range(1, p):
        z = -2*z % p
        total = (total + z*pow(j, -1, p)) % p
        if j == t:
            partial = total
    # Finite logarithm at -2, from the binomial expansion of 3^p.
    assert (p*total - (1-y-pow(3, p, q))) % q == 0
    digit = (lead//p - total + 4*partial) % p
    # Independent denominator-by-denominator evaluation, no grouping.
    v, z = 0, 1
    for j in range(1, 2*p+t+1):
        z = z*y % q
        coeff = pow(j//p, -1, q) if j % p == 0 else p*pow(j, -1, p)
        v = (v + coeff*z) % q
    assert v == p*digit
    return digit


if __name__ == "__main__":
    K = 4096
    N = 13 * 2**(K-3)
    D = lcm(*range(1, 1201))
    D //= D & -D
    pool = [p for p in range(60003, 120000, 8)
            if is_prime(p) and D % ((p-1)//2) == 0 and band(N, p)[1][0] == 2]
    assert len(pool) == 27
    ramified = pool[:5]
    modulus = D * prod(ramified)
    m = (isqrt(N)//modulus | 1) * modulus
    n = m*m
    assert m % 2 == 1 and 6*2**K < 4*n < 7*2**K
    assert (1 << 200)*abs(n-N) < N
    for p in pool:
        k = 2 if p in ramified else 0
        assert n % p**k == 0 and n % p**(k+1) != 0
        e, (s, t) = band(n, p)
        assert e > k and s == 2 and pow(-2, n, p) == 1
        assert band(N, p) == (e, (s, t))
        value = digits(p, t)
        assert value != 0
        print(f"p={p} e={e} t={t} digit={value} predicted_vW={p**k}")
    print("22 simple primes and 5 ramified primes, all local hypotheses checked")
