"""Binary polynomial controls for the grouped profile criterion, no external dependencies.

Run with python3 (without -O). These are algebraic profiles, not harmonic contacts.
"""
from itertools import combinations
from math import gcd, isqrt


def ord2(m):
    assert m > 0 and m % 2 == 1
    if m == 1:
        return 1
    a, d = 2 % m, 1
    while a != 1:
        a, d = a * 2 % m, d + 1
    return d


def rem(a, b):
    assert b > 0
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def poly_gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def data(q, M):
    assert q >= 5 and all(q % i for i in range(2, isqrt(q) + 1))
    assert M > 0 and M % q != 0
    odd = M // (M & -M)
    t, s = ord2(odd), ord2(q)
    H = {pow(2, t * i, q) for i in range(s // gcd(s, t))}
    assert len(H) == s // gcd(s, t)
    # Scale any progression's first term to 1.
    ap = 1
    for x in H - {1}:
        j = 2
        while (1 + j * (x - 1)) % q in H:
            j += 1
        ap = max(ap, j)
    qr = 0
    if 2 * len(H) == q - 1:
        assert H == {i * i % q for i in range(1, q)}
        qr = max(r for r in range(1, q) if
                 (r * (r - 1) + 1 if q % 4 == 3 else r * r) < q)
    return odd, ap, qr


def compare(q, M, support):
    odd = M // (M & -M)
    rows = {}
    b = 0
    for e in support:
        assert 0 <= e < q * M and not (b >> e & 1)
        b |= 1 << e
        j, i = divmod(e, q)
        rows[i] = rows.get(i, 0) | (1 << j)
    psi = ((1 << (q * M)) - 1) // ((1 << M) - 1)
    d = (1 << odd) | 1
    for row in rows.values():
        d = poly_gcd(d, row)
    return len(rows), poly_gcd(b, psi) == 1, d == 1


def main():
    assert __debug__
    count = 0
    # Include even M (Psi has multiple roots), many nonsingletons and
    # all support sizes in the grouped theorem for these small instances.
    for q, M in ((5, 2), (7, 3), (7, 1), (11, 1)):
        _, ap, qr = data(q, M)
        bound = max(ap, qr)
        for h in range(bound + 1):
            for indices in combinations(range(q), h):
                for mask in range((2**M - 1)**h):
                    u = mask
                    b = []
                    for i in indices:
                        u, row = divmod(u, 2**M - 1)
                        b.extend(i + q * j for j in range(M) if (row + 1) >> j & 1)
                    size, full, grouped = compare(q, M, b)
                    assert size == h and full == grouped
                    count += 1
    print("small profiles", count)
    for q, expected in ((29, (28, 0)), (59, (5, 8)), (83, (7, 9)),
                        (167, (6, 13)), (461, (5, 0))):
        M = (q - 1) // 2
        odd, ap, qr = data(q, M)
        assert (ap, qr) == expected
        r = max(ap, qr)
        # No singleton. Rows B_0=1+X+X^2 and B_i=1+X for other i.
        for positive in (False, True):
            support = [i + j*q for i in range(r) for j in (0, 1)]
            if positive:
                support.append(2*q)
            assert compare(q, M, support) == (r, positive, positive)
        print("q", q, "M", M, "odd", odd, "AP", ap, "QR", qr)
    # A relation outside the bounds: q=7, three classes; order-7
    # roots of x^3+x+1 occur among the cubes of roots of Psi.
    assert compare(7, 3, [0, 3, 9]) == (3, False, True)
    # Odd class size alone is insufficient: B0 = 1+X+X^3 divides X^7+1.
    assert compare(29, 14, [0, 29, 87]) == (1, False, False)
    print("controls passed")


if __name__ == "__main__":
    main()
