"""Certificates for harmonic-auxiliary-polynomial.md, standard library only."""

import platform
from math import comb, gcd, prod

from check_harmonic_repeated_depth import (
    certify_prime, data, mul, primitive_lift, resultant, value,
)


def strip(x, base):
    assert x > 0
    while (g := gcd(x, base)) > 1:
        x //= g
    return x


def common_root(f, g, mod):
    # Only used when every nonzero leading coefficient is a unit.
    a = [c % mod for c in f]
    b = [c % mod for c in g]
    while b:
        inv = pow(b[-1], -1, mod)
        while len(a) >= len(b):
            k = len(a) - len(b)
            c = a[-1]*inv % mod
            for j, x in enumerate(b):
                a[k+j] = (a[k+j]-c*x) % mod
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    assert len(a) == 2
    return -a[0]*pow(a[1], -1, mod) % mod


def member(poly, r, mod, mu):
    return all(sum(c*comb(j, i)*r**(j-i) for j, c in enumerate(poly) if j >= i)
               % mod**(mu-i) == 0 for i in range(mu))


def homogeneous(f, a, b):
    return sum(c*a**i*b**(len(f)-1-i) for i, c in enumerate(f))


def two_lines(A, r, D):
    n = len(A)-1
    R = (r-(pow(r, n, D**2)-1)*pow(n*pow(r, n-1, D**2), -1, D**2)) % D**2
    assert (pow(R, n, D**2)-1) % D**2 == 0 and gcd(R-1, D) == 1
    u = abs(homogeneous(A, R, 1))
    b = strip(u, D)
    v = abs(homogeneous(A, b*R+D, b))
    assert strip(gcd(u, v), A[1]) == gcd(u, D*D)
    assert gcd(b*R+D, b) == 1
    assert resultant(A, [-R, 1]) == u
    assert resultant(A, [-b*R-D, b]) == v
    return strip(gcd(u, v), A[1])


def actual(q, primes, Q, V):
    n = q*q
    A, phi = data(q)
    D = prod(primes)
    r = common_root(A, [1]*n, D)
    assert value(phi, r, D) == 0
    assert D**2 <= resultant(phi, A)
    for w in (Q, V):
        assert member(w, r, D, 1)
        assert 2*(len(w)-1) <= n and sum(map(abs, w))**2 <= A[-1]
    # Nonzero resultant proves coprimality over Q, independently of the finder.
    cross = resultant(Q, V)
    assert cross and cross % D == 0
    # Different precisions in (8a). A common factor of the coefficients
    # also tests the padding term when deg(Q2) < mu2.
    F = mul(Q, Q)
    for G in [mul(mul(V, V), V), [D**3], [-r*D**2, D**2]]:
        assert member(F, r, D, 2) and member(G, r, D, 3)
        assert resultant(F, G) % D**6 == 0
    assert member([D**2], r, D, 2)
    assert D**4 * resultant([D**2], [-r*D**2, D**2]) == D**6
    J = gcd(resultant(A, Q), resultant(A, V))
    assert strip(J, A[0]) == D == two_lines(A, r, D)
    for p in primes:
        assert p % n == 1 and value(A, r, p*p) % p == 0 and value(A, r, p*p) != 0
    print("actual", q, "D", D, "r", r, "cross", cross, "joint", J)


def shifted():
    # Mixed first and higher layers, including d > 2e.
    q = 3
    A, _ = data(q)
    for e in (1, 2, 3):
        for d in (1, 2, 3, 4, 5, 6, 7):
            D, t, m = 1, 0, 1
            r = 0
            for p, a in [(19, d), (37, 1)]:
                z = primitive_lift(q, p, 10)
                h = p**(a+1)
                u = (p**a - value(A, z, h))*pow(A[0], -1, h) % h
                t += m*((u-t)*pow(m, -1, h) % h)
                m *= h
                r += D*((z-r)*pow(D, -1, p**e) % p**e)
                D *= p**e
            B = A.copy()
            B[0] *= 1+t
            assert two_lines(B, r, D) == 19**min(2*e, d)*37
    print("shifted: 21 mixed-depth packets")


def positive_control():
    # No harmonic contact is assumed here. Only M and r enter the search.
    q = 5
    A, phi = data(q)
    p = 705429635566498619547944801
    certify_prime(p, {2: 5, 5: 2, 11: 5, 23: 1, 97: 1, 181: 1, 401: 1,
                      150901: 1, 224071: 1})
    M, r = 71248393192216360574342424901, 10581444533497479293219172037
    assert M == p*101 and value(phi, r, M) == 0 and value(A, r, p) != 0
    candidates = []
    for b in range(-40, 41):
        for a in range(1, 41):
            c = (-(a*r+b)*r + M//2) % M - M//2
            if (abs(c)+abs(b)+a)**2 <= A[-1]:
                candidates.append([c, b, a])
    assert len(candidates) >= 2
    for Q in candidates:
        assert member(Q, r, M, 1)
        assert Q[0]+22*Q[1]+22**2*Q[2] == 0
    assert any(V[1]*candidates[0][2] != V[2]*candidates[0][1] for V in candidates)
    assert gcd(M, r-22) == p
    assert p**4 > sum(c*c for c in A)*(1+22**2)**25
    print("cyclotomic only", len(candidates), "quadratics, common X-22")
    for mu in (2, 3, 4):
        Q = [1]
        for _ in range(mu):
            Q = mul(Q, candidates[0])
        assert member(Q, r, M, mu)
        assert sum(map(abs, Q))**2 <= A[-1]**mu


if __name__ == "__main__":
    print(platform.python_version())
    for p, factors in [(19, {2: 1, 3: 2}), (37, {2: 2, 3: 2}),
                       (101, {2: 2, 5: 2}), (1531, {2: 1, 3: 2, 5: 1, 17: 1}),
                       (4572551, {2: 1, 5: 2, 109: 1, 839: 1}),
                       (19970551, {2: 1, 3: 4, 5: 2, 4931: 1})]:
        certify_prime(p, factors)
    actual(3, [1531], [-2, 3, 1, 1], [-3, 0, 3, -2])
    actual(5, [4572551, 19970551], [7, -7, -10, 2, -4, -2, -2, 4, -3, 5, 3],
           [8, 6, 9, 0, 3, -1, 3, 4, -3, -5, 0, 1])
    shifted()
    positive_control()
