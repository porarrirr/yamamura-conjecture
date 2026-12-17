"""Check the signed-power cutoff at p=11 on all {3,5}-conductors.

The first part is finite by conductor_cut. The second tests all divisors of
100 squares without applying any size cutoff. Finally compute three actual
local norms up to multiplication by an 11-adic unit.
"""

from functools import cache
from fractions import Fraction
from math import isqrt, log, prod

P = 11
Q = P**2


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def rem(f, g):
    """Remainder in F_11[X], constant coefficient first."""
    f = f.copy()
    inv = pow(g[-1], -1, P)
    while len(f) >= len(g):
        shift = len(f) - len(g)
        scale = f[-1] * inv
        for j, c in enumerate(g):
            f[shift + j] = (f[shift + j] - scale * c) % P
        trim(f)
    return f


def mulmod(f, g, h):
    a = [0] * (len(f) + len(g))
    for i, c in enumerate(f):
        for j, v in enumerate(g):
            a[i + j] = (a[i + j] + c * v) % P
    return rem(trim(a), h)


@cache
def all_roots(b, d):
    """Degree of gcd(H_b/X, X^d - 1), computed by binary powering."""
    if b == 1:
        return 0
    h = [pow(i, -1, P) for i in range(1, b + 1)]
    r, x = [1], [0, 1]
    while d:
        if d % 2:
            r = mulmod(r, x, h)
        x = mulmod(x, x, h)
        d //= 2
    r[0] = (r[0] - 1) % P  # X is a unit modulo h
    r = trim(r)
    while r:
        h, r = r, rem(h, r)
    return len(h) - 1


def primitive(b, d):
    # X^d - 1 is squarefree. Remove the two proper maximal subgroups.
    count = all_roots(b, d)
    for l in (3, 5):
        if d % l == 0:
            count -= all_roots(b, d // l)
    if d % 15 == 0:
        count += all_roots(b, d // 15)
    assert count >= 0
    return count


def candidates(b):
    limit = Q**2 * b
    a = 1
    while 2 * a**2 < limit:
        d = a
        while 2 * d**2 < limit:
            if d > 1:
                yield d
            d *= 5
        a *= 3


def leading(n):
    t = 1
    while t * P <= n:
        t *= P
    return t, n // t


def norm5(n):
    """R_5 divided by (lcm(1..n)/11^e)^4, reduced modulo 121."""
    t, _ = leading(n)
    assert t >= Q
    step = t // P
    # Only multiples of step survive. The constant term is 0 modulo 121.
    a = [0] * 5
    for i in range(1, n // step + 1):
        c = P * pow(i, -1, Q) if i % P else pow(i // P, -1, Q)
        a[(step * i) % 5] += c
    assert pow(3, 5, Q) == 1 and 3 % P != 1
    return prod(sum(c * pow(3, j * r, Q) for j, c in enumerate(a))
                for r in range(1, 5)) % Q


def check_ray(one):
    # Constant in n = C * 15^(10t). All end point tests are rational.
    c = Fraction(3**30, 5**18)
    assert 53**1024 * 23 < c**1024 and c**1024 * 23 < 55**1024
    assert 2 * 29 > c > 3
    for r in (7, 13, 17):
        u = r
        while u*r <= 53:
            u *= r
        assert 55 < 2*u or (3*u < 53 and 55 < 2*r*u)
    for r, period, residue, value in ((5, 4, 1, 4), (19, 18, 9, 0), (23, 11, 3, 4)):
        assert 3**50 * 5**2 % period == residue  # t = 2
        assert (residue * 15**10) % period == residue
        assert pow(2, period, r) == 1
        assert 3 * (pow(2, residue, r) + 1) % r == value
    rho = c**2 / 6
    alpha = log(c/3) / log(rho)
    print("limit box width", alpha, "reciprocal", 1/alpha,
          "range coefficient", 1/log(1/alpha))

    n = 3**300 * 5**252  # t = 27
    assert 6 * 2**1058 < n < 7 * 2**1058
    t, b = leading(n)
    assert t == P**306 and b == 4 and n // (t // P) == 44 and 44 in one
    assert norm5(n) and norm5(n) % P == 0
    for r in range(5, 1088, 2):
        if any(r % j == 0 for j in range(2, isqrt(r) + 1)):
            continue
        e, u = 1, r
        while u*r <= n:
            e, u = e + 1, u*r
        if n // u == 2:
            z = 3 * (pow(2, n, r) + 1) % r
            if pow(z, (r - 1) // 2, r) == r - 1:
                assert (r, e, z) == (1087, 105, 776)
                print("t = 27 first Detects", r, e, z, "normalized R5 mod 121", norm5(n))
                return
    raise AssertionError("No witness found for t = 27")


def main():
    assert P % 3 != P % 5 and Q % 15 == 1
    table = {}
    for b in range(1, P):
        ds = sorted(candidates(b))
        table[b] = {d: primitive(b, d) for d in ds if primitive(b, d)}
        print("digit", b, "tested", len(ds), "contacts", table[b])
    assert table == {1: {}, 2: {5: 1}, 3: {5: 1}, 4: {5: 1},
                     5: {3: 2, 5: 1}, 6: {}, 7: {5: 1}, 8: {},
                     9: {5: 2}, 10: {3: 2}}
    # e >= 2. For a contact of degree >= 2 the resultant is zero
    # modulo 121. Every possible degree-one contact occurs at d = 5.
    assert all(row == {5: 1} for row in table.values() if sum(row.values()) == 1)
    one = [u for u in range(P, Q) if table[u // P] == {5: 1} and norm5(P * u)]
    assert len(one) == 36
    print("valuation one:", one)
    density = sum(log((u + 1) / u, P) for u in one)
    print("relative density in Q3:", density, "joint density:", density * log(7/6, 2))
    check_ray(one)
    total = outside = contacts = 0
    for a in range(1, 11):
        for c in range(1, 11):
            m = 3**a * 5**c
            n = m**2
            _, b = leading(n)
            ds = [3**i * 5**j for i in range(2*a + 1)
                  for j in range(2*c + 1) if i + j > 0]
            found = {d: primitive(b, d) for d in ds if primitive(b, d)}
            assert found == table[b]
            total += len(ds)
            outside += sum(2*d*d >= Q*Q*b for d in ds)
            contacts += len(found)
    print("divisors", total, "outside", outside, "contacts", contacts)
    for m, r, e in ((3**5 * 5**6, 67, 7), (3**3 * 5**8, 23, 10), (3**5 * 5**9, 7, 20)):
        n = m**2
        _, b = leading(n)
        h = 1 << (n.bit_length() - 1)
        assert 6*h <= 4*n < 7*h
        v = norm5(n)
        assert table[b] == {5: 1} and v and v % P == 0
        assert n // (leading(n)[0] // P) in one
        # These are controls. They also have a second-band witness.
        assert all(r % t for t in range(2, r)) and n // r**e == 2
        z = 3 * (pow(2, n, r) + 1) % r
        assert pow(z, (r - 1) // 2, r) == r - 1
        print("m", m, "n", n, "digit", b, "normalized R5 mod 121", v, "Detects", r, e)


if __name__ == "__main__":
    main()
