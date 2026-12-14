"""Exact controls for Band3Paley.lean and band3-opposite-radical.md.

All primality certificates are checked recursively. No probabilistic tests.
No attempt to certify all residual roots is made here.
"""

from functools import cache
from math import gcd, isqrt


# Coordinates in Z[2 alpha], where T=2 alpha satisfies T^2=-3T-12.
def mul(x, y):
    a, b = x
    c, d = y
    return a * c - 12 * b * d, a * d + b * c - 3 * b * d


def quad(n):
    v, t = (1, 0), (0, 1)
    while n:
        if n % 2:
            v = mul(v, t)
        t = mul(t, t)
        n //= 2
    return v


def R(n):
    a, b = quad(n)
    e = (1 << n) + 6**n - 2 * a + 3 * b
    assert e % 11 == 0
    return e // 11


def both(n):
    a, b = quad(n)
    h = gcd(a - (1 << n), b)
    return h // (h & -h)


# The complete sets of prime divisors of p-1. Multiplicities are
# unnecessary because the checker divides out every power.
CERT = {
    15999985279: [2, 3, 311, 2858161],
    18814278841: [2, 3, 5, 7, 22397951],
    26692590557: [2, 181, 36868219],
    80985032833: [2, 3, 11, 23, 75781],
    85984047353: [2, 7, 47, 4079, 8009],
    1203776662943: [2, 7, 85984047353],
    8511992168429: [2, 7, 19, 15999985279],
    10963348645481: [2, 5, 7, 11, 97, 269, 136417],
    21926697290963: [2, 10963348645481],
    55393762457773: [2, 3, 19, 80985032833],
    920921286220447: [2, 3, 7, 21926697290963],
    1991806167412387: [2, 3, 13, 8511992168429],
    3309303630734401: [2, 3, 5, 13, 863, 3389, 18133],
    55770572687546837: [2, 7, 1991806167412387],
    2180708452603714559909: [2, 17, 97, 359, 920921286220447],
    61702665422030443864343: [2, 641, 863, 55770572687546837],
    262488983660364072265563744794413: [2, 3, 17, 43, 251, 18223, 2180708452603714559909],
    481149020633943556543826610560737: [2, 3, 7, 43, 103, 109, 157, 307, 54894661, 26692590557],
    1243772901745657344568121833402549671941797715867053: [2, 3, 41, 67, 18814278841, 1203776662943, 61702665422030443864343],
}

@cache
def certify(p):
    assert p >= 2
    if p < 10**8:
        assert all(p % a for a in range(2, isqrt(p) + 1))
        return
    t = p - 1
    for a in CERT[p]:
        certify(a)
        assert t % a == 0
        while t % a == 0:
            t //= a
    assert t == 1
    # Lucas primality criterion: an element has order exactly p-1.
    assert any(
        pow(g, p - 1, p) == 1
        and all(pow(g, (p - 1) // a, p) != 1 for a in CERT[p])
        for g in range(2, 256)
    )


def chi(x, p):
    a = pow(x, (p - 1) // 2, p)
    assert a in (0, 1, p - 1)
    return -1 if a == p - 1 else a


def single(q, upper):
    certify(q)
    r = q * q if upper else q
    p = R(r) // R(q) if upper else R(r)
    certify(p)
    assert p % 8 == (1 if upper else 5)
    a, b = quad(r)
    z = ((1 << r) - a) * pow(2 * b, -1, p) % p
    assert (2 * z * z + 3 * z + 6) % p == 0
    assert pow(z, r, p) == 1 and pow(z, r // q, p) != 1
    eps = chi(1 - z, p)
    assert eps == chi(q, 11) * (1 if upper else -1)
    h = {pow(z, i, p): 1 for i in range(r)}
    for x in h:
        if x == 1:
            continue
        assert chi((1 - x) * pow(1 - z, -1, p), p) == 1
        assert chi(1 + x, p) == 1
    h.update({-x % p: eps for x in h})
    assert len(h) == 2 * r
    t = 2 * r - 2 + chi(2, p)
    for x, sign in h.items():
        assert sum(s * chi(x - y, p) for y, s in h.items()) == sign * eps * t
    assert t**2 + r * (1 + eps) ** 2 <= p
    print("singleton", q, r, p, eps, t)


def valuation(x, p):
    assert x > 0
    depth = 0
    while x % p == 0:
        x //= p
        depth += 1
    return depth


def common(q, expected):
    certify(q)
    h = both(q * q)
    assert h == expected
    if h == 1:
        return
    certify(h)
    assert both(q) == h
    # At a split p not dividing 2*3*11*13 the rational content
    # measures the smaller of the two depths; R measures their sum.
    assert h not in (2, 3, 11, 13) and chi(-39, h) == 1
    s = valuation(R(q), h)
    t = valuation(R(q * q), h)
    assert s == t == 2
    print("paired lower", q, h, (1, t - 1))


def primitive(q, height):
    certify(q)
    assert q > 13
    r = q
    for i in range(2, 2 * height + 1):
        prev = r
        r *= q
        phi = (3**r - 1) // (3**prev - 1)
        v = R(r) // R(prev)
        assert v % 24 == 1
        assert gcd(v, phi) == gcd(both(r), phi) == 1
    print("no upper primitive pair", q, height)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python's -O option")
    for q in (19, 43, 67):
        single(q, False)
    # Additional finite-field controls only: these q are below q>13.
    for q in (5, 7):
        single(q, True)
    for q in (17, 19, 23, 29, 43, 53, 67, 449, 463):
        common(q, 1)
    for q, p in ((113, 227), (239, 479), (419, 839), (491, 983), (601, 6011)):
        common(q, p)
    for q in (17, 19):
        primitive(q, 2)
    for q in (113, 239, 419, 491, 601):
        primitive(q, 1)
    print("PASS: five singleton, fourteen common-support, seven primitive controls")


if __name__ == "__main__":
    main()
