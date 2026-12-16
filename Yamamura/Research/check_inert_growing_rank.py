"""Exact finite control for inert-growing-rank.md. Only the standard library."""

from math import isqrt, prod


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def bit(a, p):
    v = pow(a, (p - 1) // 2, p)
    assert v in (1, p - 1)
    return int(v == p - 1)


def norm_ratio(d, p):
    """N((1-alpha**d)/(1-alpha)) via trace doubling and quotient-ring powering."""
    tr = -3 * pow(2, -1, p) % p
    # Current k: a,b,r are t_k, t_{k+1}, 3^k for t_k = alpha^k + beta^k.
    a, b, r = 2, tr, 1
    for digit in bin(d)[2:]:
        x = (a * a - 2 * r) % p
        y = (a * b - tr * r) % p
        z = (b * b - 6 * r) % p
        if digit == '0':
            a, b, r = x, y, r * r % p
        else:
            a, b, r = y, z, 3 * r * r % p
    value = (1 + r - a) * pow(4 - tr, -1, p) % p

    # Independent check in F_p[alpha] with alpha^2 = tr*alpha - 3.
    def mul(u, v):
        x, y = u
        z, w = v
        return ((x * z - 3 * y * w) % p, (x * w + y * z + tr * y * w) % p)

    power, base = (1, 0), (0, 1)
    while d:
        if d & 1:
            power = mul(power, base)
        base = mul(base, base)
        d //= 2
    x, y = (1 - power[0]) % p, -power[1] % p
    assert (x * x + tr * x * y + 3 * y * y - value * (4 - tr)) % p == 0
    return value


def band4(d, p):
    """Determinant of multiplication by (X^d-1)/(X-1) modulo monic K4."""
    a = -4 * pow(3, -1, p) % p

    def shift(t):
        x, y, z = t
        return -4 * z % p, (x - 2 * z) % p, (y + a * z) % p

    def mul(t, v):
        t1 = shift(t)
        t2 = shift(t1)
        return tuple((x*v[0] + y*v[1] + z*v[2]) % p for x, y, z in zip(t, t1, t2))

    power, base = (1, 0, 0), (0, 1, 0)
    while d:
        if d & 1:
            power = mul(power, base)
        base = mul(base, base)
        d //= 2
    u = (power[0] - 1, power[1], power[2])
    v = shift(u)
    w = shift(v)
    det = sum(u[i] * (v[(i+1) % 3]*w[(i+2) % 3] - v[(i+2) % 3]*w[(i+1) % 3])
              for i in range(3))
    return det * pow(a - 7, -1, p) % p


def insert(basis, row):
    while row:
        lead = row.bit_length()
        if lead not in basis:
            basis[lead] = row
            return
        row ^= basis[lead]


def main():
    m = 9 * prod((5, 7, 23))
    n = m * m
    M = 1 << (n.bit_length() - 1)
    assert 6 * M < 4 * n < 7 * M
    lower = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    ds = lower[1:] + [n // d for d in reversed(lower[:-1])]
    assert len(set(ds)) == 134 and ds[-1] == n
    small = [p for p in range(2, 271) if prime(p)]
    tested = []
    for p in small[2:] + [271]:
        a = p
        while a * p <= n:
            a *= p
        if 2 * a <= n < 3 * a:
            sign = pow(3 * (1 + pow(2, n, p)), (p - 1) // 2, p)
            if p == 271:
                assert sign == p - 1
            else:
                assert sign in (0, 1)
            tested.append(p)
    assert tested == [11, 17, 29, 67, 71, 263, 269, 271]
    print("m, n, Band-2 passes through 270, first failure:", m, n, tested[:-1], tested[-1])

    sub, full = {}, {}

    def add_probe(p, evaluate):
        twist = sum(bit(r, p) << i for i, r in enumerate(small))
        mask = sum(bit(evaluate(d, p), p) << i for i, d in enumerate(ds))
        insert(sub, twist)
        insert(full, twist | (mask << len(small)))
        return mask >> (len(ds) - 1)

    offset = next(i for i in range(936) if i % 72 == 5 and i % 13 == 4)
    lower = n // 4 + 1
    count = negatives = 0
    for p in range(lower + (offset - lower) % 936, (n - 1) // 3 + 1, 936):
        if not prime(p):
            continue
        assert 3 * p < n < 4 * p and bit(-39, p) == bit(3, p) == 1
        count += 1
        negatives += add_probe(p, norm_ratio)
    assert (count, negatives, len(sub), len(full)) == (893, 450, 55, 187)
    print("Band-3 probes, negative full signs:", count, negatives)
    print("small, joint, difference:", len(sub), len(full), len(full) - len(sub))

    extra = []
    for p in range(n // 5 + 1, (n - 1) // 4 + 1):
        if prime(p):
            assert 4 * p < n < 5 * p
            extra.append(p)
            add_probe(p, band4)
            if len(extra) == 8:
                break
    print("Band-4 probes:", extra)
    print("small, joint, difference:", len(sub), len(full), len(full) - len(sub))
    assert len(extra) == 8 and len(sub) == len(small) == 57
    assert len(full) - len(sub) == len(ds)


if __name__ == "__main__":
    main()
