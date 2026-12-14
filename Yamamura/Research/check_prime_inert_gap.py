"""Exact controls for prime-inert-gap.md. Python 3.12.16; python-flint 0.9.0."""

from itertools import product
from math import isqrt

from flint import nmod_poly as Poly


def prime(q):
    return q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))


def leg(x, p):
    y = pow(int(x), (p - 1) // 2, p)
    return -1 if y == p - 1 else y


def band(n, p):
    k = 0
    while n >= p:
        n //= p
        k += 1
    return k, n


def q3(n):
    h = 1 << (n.bit_length() - 1)
    assert 6 * h < 4 * n < 7 * h
    return h


def monic(d, p):
    return Poly([d * pow(j, -1, p) % p for j in range(1, d + 1)], p)


def geometric(n, g, p):
    """1 + ... + X^(n-1) modulo the monic g by concatenating blocks."""
    s, y = Poly([], p), Poly([1], p)
    block, x = y, Poly([0, 1], p)
    while n:
        if n % 2:
            s = (s + y * block) % g
            y = y * x % g
        block = (block + x * block) % g
        x = x * x % g
        n //= 2
    return s


def normalized(m, d, p):
    """Product of H_d over nonidentity m-th roots, for m odd."""
    if d == 1:
        return 1
    g = monic(d, p)
    return int(g.resultant(geometric(m, g, p))) * pow(d, 1 - m, p) % p


def pair_polynomial(p):
    """H_(p-1)(X) = X^((p-1)/2) (1-X) B_p(X+X^(-1))."""
    a, r = [], 0
    for i in range(1, p - 1):
        r = (r + pow(i, -1, p)) % p
        a.append(r)
    h = (p - 3) // 2
    assert a == a[::-1]
    t = Poly([0, 1], p)
    u0, u1 = Poly([2], p), t
    b = Poly([a[h]], p)
    for i in range(1, h + 1):
        b += u1 * a[h + i]
        u0, u1 = u1, t * u1 - u0
    assert b.degree() == h and int(b[h]) == 1
    return b


def full_marker(n, p):
    """Resultant against the trace polynomial for all inverse pairs."""
    b = pair_polynomial(p)
    if p == 3:
        return 1

    def mm(a, c):
        return [[(a[i][0] * c[0][j] + a[i][1] * c[1][j]) % b
                 for j in range(2)] for i in range(2)]

    one, zero = Poly([1], p), Poly([], p)
    step = [[Poly([0, 1], p), -one], [one, zero]]
    acc = [[one, zero], [zero, one]]
    j = (n - 1) // 2
    while j:
        if j % 2:
            acc = mm(acc, step)
        step = mm(step, step)
        j //= 2
    # (C_0,C_{-1}) = (1,-1).
    return int(b.resultant(acc[0][0] - acc[0][1]))


def split_marker(q, p, d, triple):
    """Gauss-sum halves and the power push of G_d, not a root search."""
    assert d > 1 and leg(q, p) == 1
    t = next(t for t in range(1, p) if t * t % p == q % p)
    gauss = [-t] + [-1] * (q - 1)
    for j in range(1, (q + 1) // 2):
        gauss[j * j % q] = 1
    phi = Poly([1] * q, p)
    plus = phi.gcd(Poly(gauss, p))
    assert plus.degree() == (q - 1) // 2
    minus = phi // plus
    x, g = Poly([0, 1], p), monic(d, p)
    yq = pow(x, q, g)
    push = Poly([], p)
    # Interpolate Res_Y(G_d(Y), X - Y^q), degree d-1 < p.
    for i in range(d):
        weight = int(g.resultant(i - yq))
        u = Poly([1], p)
        for j in range(d):
            if j != i:
                u *= (x - j) * pow(i - j, -1, p)
        push += u * weight
    assert push.degree() == d - 1 and int(push[d - 1]) == 1
    a, aa = (int(g.resultant(f % g)) for f in (plus, minus))
    b, bb = (int(push.resultant(f % push)) for f in (plus, minus))
    r, s, w = triple
    assert a * aa * pow(d, 1 - q, p) % p == r
    assert b * bb * pow(d, q - q * q, p) % p == s
    assert a * aa * b * bb * pow(d, 1 - q * q, p) % p == w
    assert (leg(a * b, p), leg(a * bb, p)) == (-1, -1)
    return a, aa, b, bb


def direct(q, p, modulus):
    """Multiply actual A/(L/p^k) on the two halves in (Z/m)[X]/Phi_(q^2)."""
    n = q * q
    k, d = band(n, p)
    pk = p**k
    terms = [(0, pk % modulus)]
    for j in range(1, n + 1):
        u, z = j, pk
        while u % p == 0:
            u //= p
            z //= p
        c = z * pow(u, -1, modulus) % modulus
        if c:
            terms.append((j, c))
    phi = Poly([int(i % q == 0) for i in range(n - q + 1)], modulus)

    def half(indices):
        out = Poly([1], modulus)
        for i in indices:
            f = [0] * n
            for j, c in terms:
                f[i * j % n] += c
            out = (out * Poly(f, modulus)) % phi
        return out

    a = half(q * i for i in range(1, q) if leg(i, q) == 1)
    b = half(i for i in range(1, n) if leg(i, q) == 1)
    bb = half(i for i in range(1, n) if leg(i, q) == -1)
    z = [a * b % phi, a * bb % phi]
    if p == 2:
        assert all(v == Poly([5], modulus) for v in z)
        return (5, 5)
    assert p == modulus == 3
    values = tuple(pow(v, (p * p - 1) // 4, phi) for v in z)
    signs = (-1, 1) if d == 2 else (1, 1)
    assert all(v == Poly([s], modulus) for v, s in zip(values, signs))
    return signs


def check_rows():
    count = 0
    for a, aa, b, bb in product(range(4), repeat=4):
        if (a + aa + b + bb) % 2:
            continue
        h = (a + aa + b + bb) // 2
        d = [min(a + b, aa + bb) % 2, min(a + bb, aa + b) % 2]
        m = [(h + r) % 2 for r in d]
        j = (a + aa) % 2
        assert j == (b + bb) % 2 == d[0] ^ d[1] == m[0] ^ m[1]
        assert m == [int((a - aa + s * (b - bb)) % 4 == 2) for s in (1, -1)]
        count += 1
    assert count == 128
    # Synthetic rows, not an evaluation of A or of the actual W.
    rows = [(3, 0, 1, 0), (1, 1, 0, 0), (2, 0, 0, 0)]
    signs = [(-1, -1, 1, 1), (1, 1, 1, -1), (-1, 1, -1, 1)]
    kernels = [0] * 7
    for k, (a, aa, b, bb) in enumerate(rows):
        h = (a + aa + b + bb) // 2
        u, v = min(a + b, aa + bb), min(a + bb, aa + b)
        for i, z in enumerate((b + bb, u, v, h + u, h + v, h, h + b + bb)):
            kernels[i] |= (z % 2) << k
    assert kernels == [1, 2, 3, 4, 5, 6, 7]

    def symbol(i, j):
        return (-1)**sum(s[j] == -1 and (kernels[i] >> k) & 1
                         for k, s in enumerate(signs))

    assert [symbol(0, i) for i in range(4)] == [-1, -1, 1, 1]
    for i in (0, 1):
        assert [symbol(3 + i, j) for j in (0, 1)] == [2 * i - 1, 1 - 2 * i]
        assert symbol(1 + i, 3) == symbol(5 + i, 2) == -1
    print("split rows:", count, "synthetic class masks:", kernels)


def check(q, probes):
    n = q * q
    assert prime(q) and q % 24 in (5, 17) and q3(n) == 2**40
    print("q,n,q mod 24:", q, n, q % 24)
    for p, k, d, expected in probes:
        assert prime(p) and band(n, p) == (k, d) and d > 1
        r, w = normalized(q, d, p), normalized(n, d, p)
        s = w * pow(r, -1, p) % p
        triple = (r, s, w)
        assert triple == expected
        print(" p,k,d,normalized:", p, k, d, triple, end=" ")
        if d == 2 and p != 3:
            assert w == (pow(2, n, p) + 1) * pow(3, -1, p) * pow(2, 1 - n, p) % p
            assert leg(w, p) == -1
            print("independent Band-2 rejection")
            continue
        assert leg(w, p) == 1
        if p in (3, 23):
            assert d == p - 1 and leg(q, p) == leg(r, p) == leg(s, p) == -1
            v = full_marker(n, p)
            assert v == (1 if p == 3 else (14 if q % 24 == 5 else 15))
            assert w == q * q * v * v % p
            assert leg(v, p) == (1 if p == 3 else -1)
            print("V =", v, "M signs:", -leg(v, p), leg(v, p))
        elif p == 47:
            halves = split_marker(q, p, d, triple)
            assert halves == (15, 38, 37, 8)
            print("halves:", halves, "D signs: -1 -1")
        else:
            assert p % 4 == 1 and leg(s, p) == 1
            assert pow(w, (p - 1) // 4, p) == p - 1
            print("P signs: -1 -1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_rows()
    for root in (5, 29, 41):
        q3(root * root)
        print("direct q, Z mod 8, inert signs at 3:",
              root, direct(root, 2, 8), direct(root, 3, 3))
    check(1313357, [(3, 25, 2, (2, 2, 1)), (23, 8, 22, (15, 14, 3)),
                    (17, 9, 14, (2, 13, 9)), (47, 7, 3, (28, 18, 34)),
                    (227, 5, 2, (10, 140, 38))])
    check(1312673, [(3, 25, 2, (2, 2, 1)), (23, 8, 22, (19, 22, 4)),
                    (677, 4, 8, (152, 1, 152)), (883, 4, 2, (60, 766, 44))])
    print("PASS: finite controls only; no assertion that W is square.")
