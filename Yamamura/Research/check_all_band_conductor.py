"""Independent integer controls for AllBandConductor and FourthBand47.

Run with Python 3.12. Coefficients are in ascending order, with [] for zero.
"""

from math import isqrt, lcm


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def digit(n, p):
    while n >= p:
        n //= p
    return n


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = a[:]
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        j = len(a) - len(b)
        t = inv * a[-1] % p
        for i, c in enumerate(b):
            a[i + j] = (a[i + j] - t * c) % p
        trim(a)
    return a


def resultant(a, b, p):
    # Euclidean swaps allow nonsplit factors, multiplicities and zero.
    acc = 1
    while len(b) > 1:
        r = remainder(a, b, p)
        if not r:
            return 0
        if len(a) % 2 == len(b) % 2 == 0:
            acc = -acc
        acc = acc * pow(b[-1], len(a) - len(r), p) % p
        a, b = b, r
    return acc * pow(b[0], len(a) - 1, p) % p if b else 0


def packet(p, b, d):
    """Res(U, G_d mod U) for U = b H_b. No factorization required."""
    u = [0] + [b * pow(i, -1, p) % p for i in range(1, b + 1)]

    def mul(a, c):
        if not a or not c:
            return []
        v = [0] * (len(a) + len(c) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(c):
                    v[i+j] += x*y
        return remainder(trim([x % p for x in v]), u, p)

    def add(a, c):
        v = a[:] + [0] * max(0, len(c) - len(a))
        for i, x in enumerate(c):
            v[i] = (v[i] + x) % p
        return trim(v)

    # After the prefix k of the binary expansion, x = X^k and g = G_k.
    x, g = [1], []
    for bit in bin(d)[2:]:
        g = add(g, mul(x, g))
        x = mul(x, x)
        if bit == '1':
            g = add(g, x)
            x = mul(x, [0, 1])
    return resultant(u, g, p)


def sign(p, a):
    r = pow(a, p // 2, p)
    return -1 if p > 2 and r == p - 1 else r


def direct(n, d, L, p):
    """Determinant of multiplication by the *original* A_n modulo G_d.

    X^d=1, and the coefficient of X^(d-1) is subtracted in every row.
    This algorithm makes no use of p-adic leading digits.
    """
    coeff = [L] + [0]*(d-1)
    for i in range(1, n+1):
        coeff[i % d] += L // i
    a = [[(coeff[(i-j) % d] - coeff[(d-1-j) % d]) % p
          for j in range(d-1)] for i in range(d-1)]
    det = 1
    for j in range(d-1):
        k = next((i for i in range(j, d-1) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            det = -det
            a[k], a[j] = a[j], a[k]
        det = det * a[j][j] % p
        u = pow(a[j][j], -1, p)
        for i in range(j+1, d-1):
            t = u * a[i][j] % p
            if t:
                for l in range(j+1, d-1):
                    a[i][l] = (a[i][l] - t*a[j][l]) % p
    return det


def small_controls():
    total = ramified = zeros = lifts = 0
    bands = set()
    for n in range(2, 52):
        L = lcm(*range(1, n+1))
        for p in primes(n):
            q = p
            while q*p <= n:
                q *= p
            b = n // q
            c = L // q * pow(b, -1, p) % p
            bands.add(b)
            assert c
            for d in range(3, n+1, 2):
                if n % d and d not in (3, 5, 7):
                    continue
                r = packet(p, b, d)
                assert direct(n, d, L, p) == pow(c, d-1, p) * r % p, (n, d, p)
                total += 1
                ramified += d % p == 0
                zeros += r == 0
                if d == 3 and p > 2:
                    h = b * sum(pow(i, -1, p) for i in range(1, b+1))
                    assert packet(p, b, d*p) == r * pow(h, p-1, p) % p
                    lifts += 1
    print("direct, ramified, zeros, lifts, digits:", total, ramified, zeros, lifts, sorted(bands))


def fixed_classes():
    good = [m % 23 for m in range(1, 47, 2)
            if sign(47, packet(47, 4, m*m)) == 1]
    assert sorted(good) == [0, 1, 7, 10, 13, 16, 22]
    assert all(packet(47, 4, r) != 0 for r in range(1, 46, 2))
    assert [sign(47, packet(47, 4, 3**j)) for j in range(1, 9)] == [1] + [-1]*7
    print("square classes of m mod 23:", sorted(good))

    # The finite CRT calculation in the paper. An irreducible factor
    # other than X has degree at most b-1.
    modulus = 2
    for p in primes(223):
        if p == 47:
            continue
        b = digit(223, p)
        modulus = lcm(modulus, *(p**j-1 for j in range(1, b)))
        if sum(pow(i, -1, p) for i in range(1, b+1)) % p == 0:
            modulus = lcm(modulus, p)
    assert modulus % 23 == 7 and modulus.bit_length() == 513
    print("CRT bits, residue modulo 23:", modulus.bit_length(), modulus % 23)


def examples():
    for m, factors in [(10614911, [10614911]), (10491361, [31, 338431])]:
        assert (factors[0] if len(factors) == 1 else factors[0]*factors[1]) == m
        assert all(q > 1 and all(q % i for i in range(2, isqrt(q)+1)) for q in factors)
        n = m*m
        assert n >> (n.bit_length()-3) == 6
        assert 4*47**8 <= n < 5*47**8
        assert all(sign(p, packet(p, digit(n, p), n)) == 1 for p in primes(43))
        assert sign(47, packet(47, 4, n)) == -1
        d2 = next(p for p in primes(521) if p >= 5 and digit(n, p) == 2
                  and sign(p, 3*(pow(2, n, p)+1)) == -1)
        assert d2 == 521
        if len(factors) == 1:
            assert sign(47, packet(47, 4, m)) == 1
        print("root, residue mod 46, first negative, first band-two negative:", m, m % 46, 47, d2)


if __name__ == "__main__":
    small_controls()
    fixed_classes()
    examples()
