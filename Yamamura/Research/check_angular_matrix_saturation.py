"""Exact principal split-prime controls for finite angular saturation."""

from itertools import product
from math import gcd, isqrt, lcm, prod

from sympy import Poly, cyclotomic_poly, isprime, symbols


X = symbols("X")
CONDUCTORS = (5, 25)
MODULI = {2: 8, 5: 25, 13: 13, 53: 53}
M = prod(MODULI.values())
PHI = {d: cyclotomic_poly(d, X, polys=True) for d in CONDUCTORS}
# Coefficients are in ascending order. Each listed value has norm p.
CERTS = {
    1272001: {5: [-36, 1, -12, 0],
              25: [0, 0, -1, 0, 1, -1, -1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1]},
    678401: {5: [9, 24, -10, -2]},
    161201: {5: [-8, 13, 5, -8],
             25: [-1, 1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 0, 0, -1]},
    122201: {5: [15, -1, -8, 3]},
    434201: {5: [-10, -12, 17, -2]},
    1378001: {5: [-33, -8, 10, 2]},
}


def square(z):
    return isqrt(z) ** 2 == z


def exact_controls():
    scale = lcm(*range(1, 26))
    A = Poly.from_list([scale // j for j in range(25, 0, -1)] + [scale], X)
    U = {}
    for d in CONDUCTORS:
        u = abs(int(PHI[d].resultant(A)))
        for q in MODULI:
            while u % q == 0:
                u //= q
        assert gcd(u, M) == 1
        U[d] = u
    assert [[U[d] % k for d in CONDUCTORS] for k in MODULI.values()] == [
        [1, 1], [1, 1], [9, 3], [28, 28],
    ]
    for p, generators in CERTS.items():
        assert p > 25 and isprime(p) and gcd(p, M) == 1
        for d, coefficients in generators.items():
            assert p % d == 1
            assert abs(int(PHI[d].resultant(Poly.from_list(coefficients[::-1], X)))) == p
    # P transfers to both columns; Q squared corrects at the pivot.
    # The final private square sets the total residue at 53.
    N25 = 1272001 * 161201
    N5 = N25 * (678401 * 122201 * 434201) ** 2
    N5other = N5 * 1378001
    assert gcd(N5 * N25 * N5other, M) == 1
    assert all(v % M == U[d] % M for (d, v) in [(5, N5), (5, N5other), (25, N25)])
    assert square(N5 * N25) and not square(N5other * N25)
    print("PASS n=25: two residue-matched tuples, eight exact principal norms")


def collision_controls():
    # Global angular sign +1 at this q, but -1 on BOTH isolated columns.
    for s, q, expected in [(5, 29, (21, 2)), (7, 53, (30, 33))]:
        n = s * s
        dyadic = 1 << (n.bit_length() - 1)
        assert 6 * dyadic <= 4 * n < 7 * dyadic
        scale = lcm(*range(1, n + 1))
        A = Poly.from_list([scale // j for j in range(n, 0, -1)] + [scale], X)
        R = tuple(abs(int(cyclotomic_poly(d, X, polys=True).resultant(A))) for d in (s, n))
        assert gcd(*R) == 1 and isprime(q)
        assert tuple(v % q for v in R) == expected
        assert all(pow(v, (q - 1) // 2, q) == q - 1 for v in R)
    print("PASS n=25,49: negative angular signs on isolated conductor columns")


def exhaustive_rows():
    trials = square_trials = 0
    for q, b, levels in [(2, 3, (0, 0, 0)), (3, 2, (0, 1, 2)), (3, 3, (1, 2, 3)),
                         (5, 2, (1, 1, 2))]:
        m = q ** b
        allowed = [[r for r in range(m) if gcd(r, m) == 1 and (r - 1) % q ** a == 0]
                   for a in levels]
        assert levels[0] == min(levels)
        all_squares = {w * w % m for w in range(m) if gcd(w, m) == 1}
        for row in product(*allowed):
            trials += 1
            total = prod(row) % m
            if total not in all_squares:
                continue
            square_trials += 1
            w = next(w for w in allowed[0] if w * w % m == total)
            transfers = [pow(u, -1, m) for u in row[1:]]
            assert all(w in allowed[0] for w in transfers)
            assert w * w * prod(transfers) % m == row[0]
    print(f"PASS {square_trials}/{trials} finite rows with compatible correction roots")


if __name__ == "__main__":
    exact_controls()
    exhaustive_rows()
    collision_controls()
