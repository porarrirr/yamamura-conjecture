"""Check two inputs from PR #664 and the even-degree sign obstruction."""

from math import isqrt
from flint import nmod_poly


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def divided_digit(n, p, x):
    """Evaluate p F_n at the order-q lift modulo p², for p < n < p²."""
    b, tail = divmod(n, p)
    modulus = p * p
    lift = pow(x, p, modulus)
    assert pow(lift, p, modulus) == lift
    value = p
    power = 1
    for j in range(1, b + 1):
        power = power * lift % modulus
        value += power * pow(j, -1, modulus)
    # The remaining denominators occur in b complete blocks and a tail.
    complete = 0
    partial = 0
    power = 1
    for j in range(1, p):
        power = power * x % p
        term = power * pow(j, -1, p) % p
        complete += term
        if j <= tail:
            partial += term
    geometric = (pow(x, b, p) - 1) * pow(x - 1, -1, p) % p
    value += p * (geometric * complete + pow(x, b, p) * partial)
    assert value % p == 0
    return value % modulus // p


def check_pair(q, p, roots, digits, orders, shifts, signs):
    n = q**2
    scale = 1 << (n.bit_length() - 1)
    assert 6 * scale < 4 * n < 7 * scale
    assert all(prime(t) for t in (q, p, *orders))
    assert (p - 1) % q == 0 and q - 1 == 2 * orders[0] * orders[1]
    assert p < n < p**2

    X = nmod_poly([0, 1], p)
    harmonic = nmod_poly([pow(i, -1, p) for i in range(1, n // p + 1)], p)
    assert harmonic.gcd(X**q - 1) == (X - roots[0]) * (X - roots[1])
    assert all(x != 1 and pow(x, q, p) == 1 for x in roots)
    assert tuple(divided_digit(n, p, x) for x in roots) == digits
    a, b = shifts
    for shift, order in zip(shifts, orders):
        assert shift != 1 and pow(shift, order, q) == 1
    for j, expected in zip((1, a, b, a * b % q), signs, strict=True):
        unit = (1 + pow(roots[0], j, p)) * (1 + pow(roots[1], j, p))
        assert pow(unit, (p - 1) // 2, p) == expected % p
    assert signs.count(-1) % 2 == 1
    print("PASS: conductor", q, "digits", digits, "unit signs", signs)


def check_local_square():
    # Reduce S_n modulo K*H before dividing out its two marked roots.
    p, n = 102299, 7307**2
    X = nmod_poly([0, 1], p)
    K = nmod_poly([pow(i, -1, p) for i in range(1, n // p + 1)], p)
    H = X**2 + 57586*X + 17064
    S = (pow(X, n, K * H * (X - 1)) - 1) // (X - 1)
    assert S.gcd(K) == H == (X - 82597) * (X - 64415)
    assert int(H(1)) == 74651 and pow(74651, (p - 1) // 2, p) == p - 1
    R = S // H
    unit = int(K.resultant(R)) * pow(int(K.leading_coefficient()), n - 3 - R.degree(), p)
    unit = unit * pow(int(H[0]), -1, p) * 93088 * 33108 % p
    assert unit == 56322 == 14956**2 % p
    print("PASS: H(1) nonsquare, normalized full unit", unit, "square")


if __name__ == "__main__":
    check_pair(121607, 729643, (596920, 584262), (265461, 489549),
               (41, 1483), (90621, 119834), (-1, 1, -1, -1))
    check_pair(7307, 102299, (82597, 64415), (93088, 33108),
               (13, 281), (1573, 1376), (1, 1, 1, -1))
    check_local_square()
