"""Small exhaustive prime-field checks of the doubled relative visibility bound.

Only character words, not the existence of a harmonic contact, are tested.
Run with python3 (standard library, without -O).
"""
from math import isqrt


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def panel(q, k):
    n = q * q
    p = k * n + 1
    z = next(w for t in range(2, p) if pow((w := pow(t, k, p)), q, p) != 1)
    assert pow(z, n, p) == 1
    h = [pow(z, i, p) for i in range(n)]

    def chi(y):
        v = pow(y % p, (p - 1) // 2, p)
        return v if v <= 1 else -1

    minus = [chi(1 - v) for v in h]
    plus = [chi(1 + v) for v in h]
    assert all(plus[i] == minus[2 * i % n] * minus[i] for i in range(1, n))
    weight = sum(minus[i] != minus[(1 + q) * i % n] for i in range(n) if i % q)
    assert weight and weight % 2 == 0

    def correlation(j, step):
        return sum(minus[i] * minus[(i + j * q) % n] + plus[i] * plus[(i + j * q) % n]
                   for i in range(0, n, step))

    lower = [correlation(j, q) for j in range(1, q)]
    assert sum(lower) == sum(minus[::q])**2 + sum(plus[::q])**2 - (2 * q - 1)
    assert max(lower) >= -2
    m = k // 2
    for j in range(1, q):
        s = correlation(j, 1)
        assert (2 + m * s)**2 <= 4 * (m - 1)**2 * p
    return weight


def main():
    count = extra = 0
    for q in range(5, 42):
        if not prime(q):
            continue
        n = q * q
        a = n - q
        bound = n - 2 * q + 3
        m = bound // 2
        assert (m * (a - 1) + 1)**2 - (m - 1)**2 * (bound * n + 1) == q * (q - 1)**2 * m
        rows = [(k * n + 1, panel(q, k)) for k in range(2, bound + 1, 2) if prime(k * n + 1)]
        new = [w for p, w in rows if 4 * p > (a - 1)**2]
        print(q, len(rows), len(new), min(new))
        count += len(rows)
        extra += len(new)
    print("panels", count, "beyond old cutoff", extra)


if __name__ == "__main__":
    main()
