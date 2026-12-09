"""Finite arithmetic checks only; not a verification of the local-field proofs."""
from math import isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = a[:]
    while a and len(a) >= len(b):
        c = a[-1] * pow(b[-1], -1, p) % p
        k = len(a) - len(b)
        for j, bj in enumerate(b):
            a[k + j] = (a[k + j] - c * bj) % p
        trim(a)
    return a


def gcd(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return [x * pow(a[-1], -1, p) % p for x in a]


def band_two_value(n, p):
    assert 2 * p < n < 3 * p
    mod = p * p
    return (p + sum(pow(-2, j, mod) *
                    (pow(j // p, -1, mod) if j % p == 0
                     else p * pow(j, -1, p))
                    for j in range(1, n + 1))) % mod


def hard(n):
    return n.bit_length() >= 3 and n >> (n.bit_length() - 3) == 6


# Singular e=1 second-band examples; nonzero quotient proves k=1.
examples = [(25, 11, 5), (6889, 2657, 224), (53361, 20857, 7591),
            (104329, 43691, 6274), (207025, 86171, 46367),
            (210681, 87211, 15652), (227529, 87211, 15466),
            (442225, 174763, 63881)]
for n, p, u in examples:
    assert hard(n) and isqrt(n) ** 2 == n and n % 2
    assert prime(p) and pow(-2, n, p) == 1
    assert band_two_value(n, p) == p * u and 0 < u < p

# Obstruction: only a prime p=1 mod q could be singular for n=q^2.
q = 29
n = q * q
assert prime(q) and hard(n)
candidates = [p for p in range(n // 3 + 1, n // 2 + 1)
              if (p - 1) % q == 0 and prime(p)]
assert candidates == [349] and pow(-2, q, 349) == 325
# Independent check of the entire prime interval.
assert all(pow(-2, n, p) != 1 for p in range(n // 3 + 1, n // 2 + 1)
           if prime(p))

# A unique critical residue root at a prime above the degree.
n, p, a = 25, 751, 80
assert prime(p) and p > n and hard(n)
f = [1] + [pow(j, -1, p) for j in range(1, n + 1)]
g = [1] * n
assert gcd(f, g, p) == [(-a) % p, 1]
assert (1 + sum(pow(j, -1, p*p) * pow(a, j, p*p)
                for j in range(1, n + 1))) % (p*p) == 249*p
print('PASS: 8 singular second-band examples, n=841 obstruction, n=25 transposition at p=751')
