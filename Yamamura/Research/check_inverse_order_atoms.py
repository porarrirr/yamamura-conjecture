"""Exact replay of inverse-order atoms and the Band-2 alignment obstruction."""
from math import gcd, isqrt, prod


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def divisors(n):
    small = [k for k in range(1, isqrt(n) + 1) if n % k == 0]
    return sorted(set(small) | {n // k for k in small})


def atom(d, cache):
    # Odd-index cyclotomic factorization of X**d+1 at X=2.
    if d not in cache:
        denominator = prod(atom(k, cache) for k in divisors(d) if k != d)
        cache[d], rem = divmod((1 << d) + 1, denominator)
        assert rem == 0
    return cache[d]


def admissible(d):
    return d > 1 and all(q % 4 == 1 for q in divisors(d) if prime(q))


def squarefree(d):
    return all(d % (k * k) for k in range(2, isqrt(d) + 1))


def band_power(n, p):
    pe = 1
    while pe * p <= n:
        pe *= p
    return pe if pe > 1 and 2 * pe <= n < 3 * pe else None


def actual_support(n, p, pe):
    support = [(0, pe % p)]
    for k in range(1, n + 1):
        m, angular = pe, k
        while m % p == 0 and angular % p == 0:
            m //= p
            angular //= p
        c = m * pow(angular % p, -1, p) % p if m % p else 0
        if c:
            support.append((k, c))
    return [(i, c) for i, c in support if c]


def actual_band_resultant(n, p, pe):
    # Independent determinant of multiplication by the *actual* reduced
    # p-normalized F_n on F_p[X]/(X**n-1). Scan all actual coefficients.
    support = actual_support(n, p, pe)
    assert len(support) == 2
    (i, a), (j, b) = support
    cycles = gcd(n, j - i)
    length = n // cycles
    # X**i is a shift of determinant +1 since n is odd.
    circulant = pow((pow(a, length, p) - pow(-b, length, p)) % p, cycles, p)
    # Divide out the X-1 factor; no CRT/separability requirement for resultants.
    return circulant * pow((a + b) % p, -1, p) % p


def q3(n):
    a = 1 << (n.bit_length() - 1)
    return 6 * a <= 4 * n < 7 * a


def jacobi(a, m):
    assert m > 0 and m % 2
    sign = 1
    a %= m
    while a:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                sign = -sign
        if a % 4 == m % 4 == 3:
            sign = -sign
        a, m = m % a, a
    return sign if m == 1 else 0


def offset_table(j):
    b = ((1 << j) + 1) // 3
    values = {t: jacobi((1 - pow(-2, t, b)) * pow(3, -1, b), b)
              for t in range(1, j) if gcd(t, j) == 1}
    assert all(v in (-1, 1) and v == -values[j - t] for t, v in values.items())
    return {t for t, v in values.items() if v == -1}


def actual_dense_resultant(n, p, pe):
    # Multiply directly modulo S_n by reducing X**n to 1 and subtracting
    # the top coefficient times S_n. This also works if F_n(1) vanishes.
    coeffs = dict(actual_support(n, p, pe))
    m = [[(coeffs.get((i - j) % n, 0) - coeffs.get((n - 1 - j) % n, 0)) % p
          for j in range(n - 1)] for i in range(n - 1)]
    det = 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n - 1) if m[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            m[j], m[pivot] = m[pivot], m[j]
            det = -det
        det = det * m[j][j] % p
        inv = pow(m[j][j], -1, p)
        for i in range(j + 1, n - 1):
            a = m[i][j] * inv % p
            for k in range(j, n - 1):
                m[i][k] = (m[i][k] - a * m[j][k]) % p
    return det % p


def main():
    cache = {1: 3}
    count = 0
    for d in range(2, 1501):
        if admissible(d):
            assert atom(d, cache) % 8 == (3 if squarefree(d) else 1)
            count += 1
    # Composite exact order at a verified strict-Q3 degree.
    controls = [(57, 11, 5), (83, 2731, 13), (1777, 1091, 545)]
    for s, p, d in controls:
        n = s * s
        assert q3(n) and prime(p) and p % 8 == 3
        assert exact_order(d, p) and (n + 1) % d == 0
        assert atom(d, cache) % p == 0
        pe = band_power(n, p)
        assert pe
        j = actual_band_resultant(n, p, pe)
        # The leading scalar normalization has even exponent n-1.
        assert j == pow(2, -n, p)
        assert pow(j, (p - 1) // 2, p) == p - 1
        print(f"n={n}, p={p}, p^e={pe}, exact order={d}, normalized resultant={j}")
    for s in (5, 7, 29, 59, 79):
        n = s * s
        assert q3(n)
        m = (n + 1) // 2
        assert all(m // d in (1, 5, 17) for d in divisors(m) if d > 1)
        for p in range(11, n // 2 + 1, 8):
            assert not (prime(p) and band_power(n, p) and pow(-2, n + 1, p) == 1)
    assert offset_table(5) == {2, 4}
    assert offset_table(7) == {2, 3, 6}
    symbols = sum(len(offset_table(j)) * 2 for j in range(5, 151, 2) if j % 3)
    aggregate = 0
    for j in (5, 13, 17, 25, 29, 65, 85, 125):
        assert admissible(j)
        neg = offset_table(j)
        roots = [s for s in range(1, j) if gcd(s, j) == 1]
        assert 2 * sum((pow(2, -1, j) * s * s) % j in neg for s in roots) == len(roots)
        b = ((1 << j) + 1) // 3
        for s in range(1, 30, 2):
            if gcd(s, j) != 1:
                continue
            t = (s * s + j) // 2
            c = ((1 << t) + 1) // 3
            assert t % 2 and gcd(b, c) == 1
            assert jacobi(-b, c) == (-1 if t % j in neg else 1)
            assert c % 3 or jacobi(-b, 3) == 1
            aggregate += 1
    for n, j, p, d in [(49, 5, 19, 9), (841, 5, 283, 47),
                        (3481, 5, 1163, 83), (6241, 7, 2273, 568)]:
        assert q3(n) and prime(p) and exact_order(d, p)
        assert (n + j) % d == 0 and jacobi(-2, p) == 1
        assert jacobi(-(((1 << j) + 1) // 3), p) == -1
        pe = band_power(n, p)
        assert pe and jacobi(actual_band_resultant(n, p, pe), p) == -1
    assert all(jacobi(actual_band_resultant(25, p, band_power(25, p)), p) != -1
               for p in range(5, 13, 2) if prime(p) and band_power(25, p))
    assert jacobi(actual_dense_resultant(25, 3, 9), 3) == 1
    assert actual_dense_resultant(25, 7, 7) == 3
    assert (((1 << 47) + 1) // 3) % 283 == 0
    n, j = 57**2, 5
    t = (n + j) // 2
    assert prime(t) and t % j in offset_table(j) and 2 * t + 1 > n
    assert jacobi(-11, ((1 << t) + 1) // 3) == -1
    print(f"{count} atom residues; 3 inverse replays; 5 Q3 misses")
    print(f"{symbols} offset character classes; {aggregate} aggregate signs; 4 offset replays and 1 Band-3 escape")


def exact_order(d, p):
    return pow(-2, d, p) == 1 and all(pow(-2, k, p) != 1 for k in divisors(d) if k < d)


if __name__ == "__main__":
    main()
