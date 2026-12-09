from math import gcd, isqrt, lcm

P = 19
A, B = 7, 17
ZA, ZB = 292, 245


def det(matrix):
    # Fraction-free Bareiss, with row swaps.
    a = [r[:] for r in matrix]
    sign, last = 1, 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            j = next((j for j in range(k + 1, len(a)) if a[j][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                assert num % last == 0
                a[i][j] = num // last
            a[i][k] = 0
        last = pivot
    return sign * a[-1][-1]


def cyclonorm(m, d):
    # Phi_d = X^(2h) + X^h + 1, d in {3,9}.
    h, L = d // 3, lcm(*range(1, m + 1))
    deg = 2 * h
    cols = []
    for i in range(deg):
        c = [0] * (deg + m - 1)
        for j in range(1, m + 1):
            c[i + j - 1] = L // j
        for j in range(len(c) - 1, deg - 1, -1):
            c[j - h] -= c[j]
            c[j - deg] -= c[j]
        cols.append(c[:deg])
    return det([list(r) for r in zip(*cols)])


def mul(u, v):
    c = u[1] * v[1]
    return ((u[0] * v[0] - c) % P,
            (u[0] * v[1] + u[1] * v[0] + 8 * c) % P)


def power(u, n):
    r = (1, 0)
    while n:
        if n & 1:
            r = mul(r, u)
        u = mul(u, u)
        n //= 2
    return r


def sub(u, v):
    return tuple((x - y) % P for x, y in zip(u, v))


def norm(u):
    z = mul(u, power(u, P))
    assert z[1] == 0
    return z[0]


def prefix(q, z):
    mod = P * P
    v = sum((1 if j % P == 0 else P) *
            pow(j // P if j % P == 0 else j, -1, mod) *
            pow(z, j, mod) for j in range(1, q + 1)) % mod
    assert v % P == 0
    return v // P


def legendre(v):
    c = pow(v % P, (P - 1) // 2, P)
    return -1 if c == P - 1 else c


def main():
    expected = [(1, 1, 1), (3, 57, 3), (13, 69697, 1),
                (103, 1978957, 1), (2299, 34453406629, 19)]
    for m, row in enumerate(expected, 1):
        x, y = cyclonorm(m, 3), cyclonorm(m, 9)
        assert (x, y, gcd(x, y)) == row
    # Independent coefficient comparison for H_5 factorization.
    coeff = [1]
    for f in [[0, 1], [-A, 1], [-B, 1], [1, -8, 1]]:
        out = [0] * (len(coeff) + len(f) - 1)
        for i, x in enumerate(coeff):
            for j, y in enumerate(f):
                out[i + j] += x * y
        coeff = out
    assert [4 * c % P for c in coeff] == [0] + [pow(j, -1, P) for j in range(1, 6)]
    assert legendre(60) == -1
    assert pow(ZA, 3, P**2) == pow(ZB, 9, P**2) == 1
    assert ZA % P == A and ZB % P == B
    assert pow(A, 1, P) != 1 and pow(B, 3, P) != 1
    t = (0, 1)
    assert power(t, 10) == (18, 0) and power(t, 4) != (1, 0)
    assert power(t, 20) == (1, 0)
    denominator = ((A - 1) * (B - 1) * norm(sub(t, (1, 0))) *
                   norm(sub(t, (A, 0))) * norm(sub(t, (B, 0)))) % P
    assert {s*s % 20 for s in range(1, 20, 2)} == {1, 5, 9}
    classes = [-norm(sub(power(t, r), (1, 0))) * pow(denominator, -1, P) % P
               for r in (1, 5, 9)]
    assert classes == [8, 10, 12] and all(legendre(x) == -1 for x in classes)
    square, nonsquare, deep = [], [], []
    for q in range(95, 114):
        a, b = prefix(q, ZA), prefix(q, ZB)
        chi = legendre(a*b)
        (deep if chi == 0 else square if chi == -1 else nonsquare).append(q)
    assert square == [98, 101, 103, 106, 109, 110, 113]
    assert nonsquare == [95, 97, 99, 100, 102, 105, 107, 108, 111, 112]
    assert deep == [96, 104]
    s, e = 3579, 5
    n = s*s
    assert n % 9 == 0 and n % P != 0
    q = 2**(n.bit_length() - 3)
    assert 6*q <= n < 7*q and n//P**(e-1) == 98
    assert (prefix(98, ZA), prefix(98, ZB)) == (4, 18)
    # Independent actual witness at a different prime: #151 band two.
    p = 2069
    assert all(p % j for j in range(2, isqrt(p) + 1))
    assert n % p != 0 and 2*p*p <= n < 3*p*p
    r = 3 * (pow(2, n, p) + 1) % p
    assert r == 1592 and pow(r, (p-1)//2, p) == p-1
    print('PASS: five exact resultant pairs, fifth-band factorization, three norm classes, 19 prefix cells, hard-quarter cancellation and alternate witness')


if __name__ == '__main__':
    main()
