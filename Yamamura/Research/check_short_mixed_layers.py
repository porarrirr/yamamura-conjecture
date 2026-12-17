"""Finite short-progression checks for the mixed-layer argument, standard library only."""

from math import gcd, isqrt


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def factors(n):
    ans = []
    j = 2
    while j * j <= n:
        while n % j == 0:
            ans.append(j)
            n //= j
        j += 1
    if n > 1:
        ans.append(n)
    return ans


def jacobi(x, y):
    ans = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if y % 8 in (3, 5):
                ans = -ans
        if x % 4 == y % 4 == 3:
            ans = -ans
        x, y = y % x, x
    assert y == 1
    return ans


def test_primes(nlo, nhi, c):
    for p in range(5005, 500001, 8):
        s = (p - 1) // 4
        if gcd(s, c) != 1 or not prime(p):
            continue
        fac = factors(s)
        if len(fac) < 2 or len(set(fac)) != len(fac):
            continue
        pe = p
        while 2 * pe * p <= nlo:
            pe *= p
        if not (2 * pe < nlo <= nhi < 3 * pe):
            continue
        order = 4 * s
        for r in fac:
            if pow(2, order // r, p) == 1:
                order //= r
        if (order // 4) ** 2 > p:
            yield p


def bit(v, p):
    """Check G_v(-2) by doubling the length, and the sign via Euler's criterion."""
    h = v % (p - 1)
    power, total = 1, 0
    for digit in bin(h)[2:]:
        total = (total * (1 + power)) % p
        power = power * power % p
        if digit == "1":
            total = (total + power) % p
            power = -2 * power % p
    z = 3 * (1 + pow(2, h, p)) % p
    assert 9 * total % p == z
    symbol = jacobi(total, p)
    assert symbol % p == pow(z, (p - 1) // 2, p)
    return int(symbol < 0)


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def check(c):
    first = isqrt(13 << 1201) // c + 1
    first += 1 - first % 2
    qs = range(first, first + 512, 2)
    nlo, nhi = (c * qs[0]) ** 2, (c * qs[-1]) ** 2
    assert 6 << 1202 <= nlo <= nhi < 7 << 1202
    primes = list(test_primes(nlo, nhi, c))
    divs = [a for a in range(1, c*c+1) if c*c % a == 0]
    small = [sum(bit(a, p) << j for j, a in enumerate(divs[1:])) for p in primes]
    unshared = 0
    least = len(primes)
    for q in qs:
        unshared += gcd(c, q) == 1
        large = [a * v for v in (q, q*q) for a in divs]
        rows = [u + sum(bit(v, p) << j for j, v in enumerate(large, len(divs) - 1))
                for u, p in zip(small, primes)]
        assert rank(rows) == 3 * len(divs) - 1
        least = min(least, sum(row >> (3 * len(divs) - 2) for row in rows))
    print(c, len(primes), len(qs) - unshared, 3 * len(divs) - 1, least)


if __name__ == "__main__":
    for cofactor in (1, 9, 15):
        check(cofactor)
