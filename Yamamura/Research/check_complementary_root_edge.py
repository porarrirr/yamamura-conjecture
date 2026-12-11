#!/usr/bin/env python3
"""Exact reflection-pair exclusions for fixed offsets, plus an actual control."""
from math import gcd, isqrt, lcm, prod
from random import Random
from flint import fmpz_mod_poly_ctx
from sympy import Poly, Rational, primerange, symbols

X, W = symbols("X W")
x, w = Poly(X, X), Poly(W, W)


def trim(n, m):
    """Remove from n all prime support shared with m, without factoring n."""
    while (d := gcd(n, m)) != 1:
        n //= d
    return n


def in_reflection_coordinate(f):
    """f(X)=A(W)+X B(W), W=X(1-X)."""
    A, B, a, b = 0 * w, 0 * w, w**0, 0 * w
    for j in range(f.degree() + 1):
        A += f.nth(j) * a
        B += f.nth(j) * b
        a, b = -w * b, a + b
    assert A.compose((x * (1 - x)).replace(X, W)).replace(W, X) + x * (
        B.compose((x * (1 - x)).replace(X, W)).replace(W, X)
    ) == f
    return 2 * A + B, B


def row(c):
    k = 2 * c - 1
    L = lcm(*range(1, k + 1))
    V = Poly(sum((L // i) * X ** (k - i) for i in range(1, k + 1)), X)
    U = V.compose(1 - x)
    P = x**k * U
    D = P + (1 - x)**k * V
    assert D.degree() == k - 1

    def h(F):
        return sum((a * P**i[0] * D ** (F.degree() - i[0])
                    for i, a in F.terms()), 0 * x)

    M = x ** ((c - 1) ** 2) * h(U) * D - U * h(D)
    content, K = M.primitive()
    assert K.degree() == (c - 1) ** 2 + 2 * k * (k - 1)
    return U, V, P, D, K, int(content)


def coeffs(F):
    return [int(a) for a in F.coeffs()]


def convert(ctx, F):
    return ctx([int(F.nth(i)) for i in range(F.degree() + 1)])


def common_zero_modulus(M, rawF, rawA, rawB):
    """Prime support of common zeros over algebraic closures, without factoring M.

    Unit-leading Euclid specializes at every prime of M. A nonunit pivot
    splits the primes where it vanishes from the remaining primes. Its gcd
    with M may keep only a lower prime power, which preserves prime support.
    The input F has unit leading coefficient in the first pass.
    """
    C = fmpz_mod_poly_ctx(M)
    F, A, B = map(C, (rawF, rawA, rawB))
    while A:
        lc = int(A.leading_coefficient())
        d = gcd(M, lc)
        if d != 1:
            assert 1 < d < M
            good = trim(M, lc)
            inputs = coeffs(F), coeffs(A), coeffs(B)
            a = common_zero_modulus(d, *inputs)
            b = common_zero_modulus(good, *inputs) if good > 1 else 1
            return a * b
        F, A = A, F % A.monic()
    if F.degree() <= 0:
        return 1
    if not B:
        return M
    return common_zero_modulus(M, coeffs(B), coeffs(F), [])


def check_composite_sieve():
    """Independent small prime-by-prime stress test, including p-power pivots."""
    primes = (2, 3, 5, 7, 11)
    modulus = prod(p ** (1 + i % 3) for i, p in enumerate(primes))
    random = Random(115)
    for _ in range(100):
        F = [random.randrange(modulus) for _ in range(random.randrange(1, 8))] + [1]
        A = [random.randrange(modulus) for _ in range(random.randrange(8))]
        B = [random.randrange(modulus) for _ in range(random.randrange(8))]
        common = common_zero_modulus(modulus, F, A, B)
        for p in primes:
            C = fmpz_mod_poly_ctx(p)
            check = C(F).gcd(C(A)).gcd(C(B)).degree() > 0
            assert (common % p == 0) == check


def torsion_cut(M, F, c):
    """Check all degrees up to deg F for the two required torsion orders."""
    assert gcd(M, int(F.LC())) == 1
    C = fmpz_mod_poly_ctx(M)
    T = convert(C, F).monic()
    Z = C([0, 1])
    for f in range(1, T.degree() + 1):
        e = (c**f - 1)**2
        A, B = Z.pow_mod(e, T) - 1, (1 - Z).pow_mod(e, T) - 1
        assert common_zero_modulus(M, coeffs(T), coeffs(A), coeffs(B)) == 1, (c, f)


def reflected_stationary(N, p):
    """Direct check of the whole leading harmonic stationary gcd."""
    C = fmpz_mod_poly_ctx(p)
    Z = C([0, 1])
    b = N
    while b >= p:
        b //= p
    H = C([0] + [pow(i, -1, p) for i in range(1, b + 1)])
    J = H.gcd(Z.pow_mod(N, H) - 1)
    S = J.gcd(J(1 - Z))
    return J, S


def exceptional(c, p, row_data):
    """Recheck a known prime; even at large p the projected check is cheap."""
    assert p > c*c and p > 2 and not any(p % j == 0 for j in range(2, isqrt(p) + 1))
    U, V, P, D, K, _ = row_data
    C = fmpz_mod_poly_ctx(p)
    Z = C([0, 1])
    N = (p - c)**2

    def tor(F):
        if F.degree() <= 0:
            return F
        F = F.gcd(Z.pow_mod(N, F) - 1)
        return F.gcd((1 - Z).pow_mod(N, F) - 1) if F.degree() > 0 else F

    pole = convert(C, U).gcd(convert(C, V))
    J = convert(C, K)
    J = J.gcd(J(1 - Z))
    if J.degree() > 0:
        J = J.gcd(convert(C, D) * Z.pow_mod(p, J) - convert(C, P))
    odds = (tor(pole).degree(), tor(J).degree())
    if p < 10000:
        assert reflected_stationary(N, p)[1].degree() == 0, (c, p, odds)
    else:
        assert odds == (0, 0), (c, p, odds)
    return odds


def certify(c, known, expected_gates, expected_mid):
    row_data = row(c)
    U, V, _, _, K, content = row_data
    small = prod(primerange(c*c + 1))
    assert trim(abs(content), small) == 1
    omitted = small * prod(known)
    E, O = in_reflection_coordinate(K)

    # The E/O resultant gives the universe. Subresultants give certified
    # annihilating polynomials for each subset of prime support.
    R = abs(int(E.resultant(O)))
    assert R != 0
    M = trim(R, omitted)
    gates = []
    for q in sorted(E.subresultants(O), key=lambda q: q.degree()):
        if not q.degree():
            continue
        good = trim(M, int(q.LC()))
        if good == 1:
            continue
        M //= good
        gates.append((q.degree(), good.bit_length()))
        torsion_cut(good, q.compose((x * (1 - x)).replace(X, W)).replace(W, X), c)
    assert M == 1 and gates == expected_gates

    # Common denominator zero must be a common U,V root. The midpoint
    # needs separate handling when the two equations used to split E,O agree.
    poles = abs(int(U.resultant(V)))
    assert poles != 0 and trim(poles, omitted) == 1
    midpoint = abs(int(K.eval(Rational(1, 2)) * 2**K.degree()))
    mid = trim(gcd(midpoint, 2**((c - 1)**2) - 1), omitted)
    assert mid == prod(expected_mid)
    candidates = sorted(set(known) | set(expected_mid))
    print(f"offset {c}: gates {gates}; exception replay "
          f"{[(p, exceptional(c, p, row_data)) for p in candidates]}")


def actual_control():
    p, n, height, m = 11, 115**2, 3, 11**3
    assert p**height <= n < p**(height + 1) and n // p**height == 9
    k = n.bit_length() - 1
    assert 6 * 2**k <= 4 * n < 7 * 2**k
    C = fmpz_mod_poly_ctx(p)
    Z = C([0, 1])
    pair = (Z - 3) * (Z - 9)
    assert 3 + 9 == 1 + p and 3 * 9 % p != 1
    assert reflected_stationary(n, p) == (pair, pair)
    assert pow(3, 5, p) == pow(9, 5, p) == 1

    H = C([0] + [pow(i, -1, p) for i in range(1, 10)])
    S = (Z**n - 1) // (Z - 1)
    other = int((S // pair).resultant(H))
    assert other == 2
    depths, units, values = [], [], []
    for r in (3, 9):
        z = pow(r, p**2, m)
        assert z % p == r and pow(z, n, m) == 1
        value = 0
        for i in range(n, 0, -1):
            j, v = i, 0
            while j % p == 0:
                j //= p
                v += 1
            value = (value * z + p**(height - v) * pow(j, -1, m)) % m
        value = (value * z + p**height) % m
        # Direct regrouping by order five, independent of Horner.
        assert pow(z, 5, m) == 1
        buckets = [0] * 5
        for i in range(1, n // p + 1):
            j, d = i, 1
            while j % p == 0:
                j //= p
                d += 1
            buckets[i % 5] = (buckets[i % 5] + p**(height - d) * pow(j, -1, m)) % m
        assert sum(b * pow(z, p * j, m) for j, b in enumerate(buckets)) % m == value
        values.append(value)
        v, unit = 0, value
        assert unit
        while unit % p == 0:
            v += 1
            unit //= p
        depths.append(v)
        units.append(unit % p)
    normal_unit = other * prod(units) % p
    disc_v = sum(depths) - height * (n - 1)
    assert values == [1023, 242] and depths == [1, 2] and units == [5, 2]
    assert normal_unit == 9 and disc_v == -39669
    print(f"n={n}, p={p}: split reflection pair (3,9); depth {depths}, "
          f"unit {normal_unit}, discriminant valuation {disc_v}")


if __name__ == "__main__":
    check_composite_sieve()
    certify(2, (5,), [(1, 17)], ())
    certify(4, (19, 73, 151), [(1, 967)], ())
    certify(6, (89, 97, 601, 863, 1433, 5749, 26606059), [(1, 6472)], (1801,))
    actual_control()
