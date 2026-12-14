"""Exact controls for prime-rational-polarization.md. Requires python-flint 0.9.0."""

from itertools import product
from math import gcd, lcm
from sys import version_info

import flint
from flint import fmpq_poly as Q
from flint import fmpz as Z
from flint import fmpz_poly as P


def jac(a, m):
    assert m > 0 and m % 2
    return 1 if m == 1 else int(Z(a % m).jacobi(m))


def check_parity():
    def h(x, y):
        m = min(x, y)
        return m - h(m, abs(x-y)) if m else 0

    for x, y in product(range(101), repeat=2):
        assert 0 <= h(x, y) <= min(x, y)
        assert (h(x, y) - x*y) % 2 == 0
    for f in product([1, 2, 3], repeat=3):
        for v in product(range(5), repeat=3):
            total = sum(fi * vi for fi, vi in zip(f, v))
            for i, x in enumerate(v):
                e = x + sum((fj - (i == j)) * h(x, y)
                            for j, (fj, y) in enumerate(zip(f, v)))
                assert (e - x * total) % 2 == 0
    print("overlap: 10201 pairs; weighted correction: 3375 triples")


def check_nonsplit():
    # Artificial contact orbit: D(T)=1+T+T^3 is irreducible over F5.
    # Its roots lie outside F25, even though the character test runs there.
    assert all((1 + t + t**3) % 5 for t in range(5))
    count = 0
    for a, b in product(range(5), repeat=2):
        # t=a+b*w, w^2=2. Use the norm to evaluate the character.
        c, e = 1 + a + a**3 + 6*a*b*b, b + 3*a*a*b + 2*b**3
        s = jac(c*c - 2*e*e, 5)
        assert s and (b or s == 1)
        count += s == -1
    assert count >= 6
    print("nonsplit artificial cubic over F5: negative parameters in F25 =", count)


def at_mod(H, z, m):
    r = 0
    for a in reversed(H.coeffs()):
        r = (r*z + int(a)) % m
    return r


def layer(A, d, special):
    H = P.cyclotomic(d)
    R = int(H.resultant(A))
    assert R > 0 and gcd(R, 2 * d) == 1
    g, B, _ = Q(A % H).xgcd(Q(H))
    assert g == 1
    assert R == int(B.denom()) * (31 if special else 1)
    if special:
        assert R % 31**2 == 0 and R % 31**3
        assert [x for x in range(31)
                if at_mod(H, x, 31) == at_mod(A, x, 31) == 0] == [2, 4]
    m = R // (31**2 if special else 1)
    # Candidate evaluation is verified by both equations and cardinality.
    C = B.numer()
    z = -int(C[H.degree()-1]) * pow(int(C[0]), -1, m) % m
    assert at_mod(H, z, m) == at_mod(A, z, m) == 0
    rev = [0] * d
    for j, c in enumerate(A.coeffs()):
        rev[-j % d] += int(c)
    return H, R, m, z, P(rev)


def forward(A, H, rev, mask):
    w, u, v = mask
    if v == 0:
        t = u if w == 1 else w
        den = int(H(-t))
        z = -pow(t, -1, den) if w == 1 else -t
        return jac(at_mod(A, z, den), den)
    assert w == 1
    B = P([v, u, 1])
    F, G = H % B, rev % B
    a, b, m, r = map(int, (F[1], F[0], G[1], G[0]))
    g = gcd(a, b)
    c, e = a // g, b // g
    D = e*e - u*c*e + v*c*c
    assert g*g*D == int(H.resultant(P(list(mask))))
    return jac(r*r - u*r*m + v*m*m, g) * jac(r - e*m*pow(c, -1, D), D)


def check_actual(q):
    n = q*q
    L = lcm(*range(1, n+1))
    A = P([L] + [L // i for i in range(1, n+1)])
    layers = [layer(A, d, q == d == 5) for d in (q, n)]
    assert gcd(layers[0][1], layers[1][1]) == 1
    if q == 5:
        assert gcd(layers[1][1], 31) == 1
        assert layers[0][2] == 198680122198297661523199854404771914841
    h = 4*q
    masks = [(1, h*t, 0) for t in range(1, 9)]
    masks += [(h*t, 1, 0) for t in range(1, 9)]
    masks += [(1, h*i, h*j) for i, j in product(range(1, 5), repeat=2)]
    accepted, neg = 0, [0, 0, 0]
    for k, mask in enumerate(masks):
        U = P(list(mask))
        raw = correction = independent = 1
        for j, (H, _, m, z, rev) in enumerate(layers):
            local = forward(A, H, rev, mask)
            if q == 5 and mask == (1, 20, 20):
                assert local == 1
            extra = jac(int(U(2)*U(4)), 31) if q == 5 and j == 0 else 1
            survivor = jac(at_mod(U, z, m), m)
            assert local == survivor * extra
            raw *= local
            correction *= extra
            independent *= survivor
        if q == 5 and mask == (1, 20, 20):
            assert (raw, correction, independent) == (1, -1, -1)
            print("q=5 P=1+20X+20X^2: raw=+1 correction=-1 projected=-1")
        if raw:
            assert raw * correction == independent
            accepted += 1
            neg[min(k//8, 2)] += independent == -1
    print(f"q={q}: admissible={accepted}/{len(masks)} negatives(L1,L2,Q)={neg}")
    assert neg[0] + neg[1] > 0 and neg[2] > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions")
    print("Python", ".".join(map(str, version_info[:3])), "python-flint", flint.__version__)
    check_parity()
    check_nonsplit()
    for prime in (5, 7, 11, 13):
        check_actual(prime)
    print("PASS")
