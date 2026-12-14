"""Checks for contrast-uniform.md, independent of FLINT and of the large e.

Run with ordinary Python, not -O. The independent C++ all-band scan is
required for the stated one-million cutoff; here we recheck its positives.
"""
from fractions import Fraction
from math import comb, isqrt


def prime(p):
    assert p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def ord257(a):
    return next(k for k in range(1, 257) if pow(a, k, 257) == 1)


def norm(phi, coeff):
    # Determinant over Q of multiplication by coeff modulo monic phi.
    d, rows = len(phi)-1, []
    for i in range(d):
        u = [0]*i + coeff[:]
        for j in reversed(range(d, len(u))):
            for a in range(d):
                u[j-d+a] -= u[j]*phi[a]
        rows.append(list(map(Fraction, u[:d])))
    det = Fraction(1)
    for i in range(d):
        j = next(j for j in range(i, d) if rows[j][i])
        if j != i:
            rows[i], rows[j] = rows[j], rows[i]
            det = -det
        det *= rows[i][i]
        for j in range(i+1, d):
            t = rows[j][i] / rows[i][i]
            rows[j] = [x-t*y for x, y in zip(rows[j], rows[i])]
    assert det.denominator == 1
    return det.numerator


def check_constants():
    for p in (3, 19, 257, 1459, 548461):
        prime(p)
    H = [0] + [2520//i for i in range(1, 10)]
    assert sum(H) == 7129
    A, B = norm([1, 1, 1], H), norm([1, 0, 0, 1, 0, 0, 1], H)
    assert (A, B) == (3109591, 98481394090065580021)
    assert (A % 257, B % 257) == (148, 45)
    assert ord257(A) == ord257(B) == ord257(19) == 256
    assert A**3 * pow(B, -1, 257) % 257 == pow(19, 216, 257) == 17
    assert ord257(17) == 32
    h, hits = Fraction(0), []
    for i in range(1, 69):
        h += Fraction(1, i)
        if h.numerator % 3 == 0:
            hits.append(i)
    assert hits == [2, 7, 22]
    print("A, B, positive harmonic nodes at 3:", A, B, hits)


def test_hit(p, b, z):
    return sum(pow(z, i, p)*pow(i, -1, p) for i in range(1, b+1)) % p == 0


def check_joint_cells():
    p = 19
    joint = {}
    for b in range(1, p):
        roots = [z for z in range(2, p) if pow(z, 9, p) == 1 and test_hit(p, b, z)]
        if {pow(z, 3, p) == 1 for z in roots} == {True, False}:
            joint[b] = sorted(roots, key=lambda z: pow(z, 3, p) != 1)
    assert joint == {5: [7, 17], 10: [11, 9]}
    p, b = 548461, 245357
    t = [0]*9
    for i in range(1, b+1):
        t[i % 9] += pow(i, -1, p)
    t = [a % p for a in t]
    assert t == [239202, 502017, 172843, 291767, 18513, 95971, 72852, 330706, 253261]
    for z, order in ((71813, 3), (135004, 9)):
        assert pow(z, order, p) == 1 and pow(z, order//3, p) != 1
        assert sum(a*pow(z, i, p) for i, a in enumerate(t)) % p == 0
    assert ord257(p) == 64
    print("joint cells rechecked at 19 and 548461; ord_257(548461) = 64")


def prefix_tree(z, b):
    # B_h(m) stored at fixed absolute precision p^L.
    p, L = 19, 12
    Q = p**L
    w = pow(z, p**(L-1), Q)
    assert pow(w, p, Q) == w and w % p == z
    B = sum(pow(w, i, Q)*pow(i, -1, Q) for i in range(1, b+1)) % Q
    assert B % p == 0
    wt = [sum(pow(w, r, Q)*pow(r, -1-j, Q) for r in range(1, p)) % Q for j in range(L)]

    def blocks(m, h):
        q = p**(L-h)
        wm, vi, moments = pow(w, m, q), pow(1-w, -1, q), []
        for k in range(L-h):
            a = int(k == 0) - pow(m, k, q)*wm
            a += w*sum(comb(k, j)*moments[j] for j in range(k))
            moments.append(a*vi % q)
        return sum((-p)**k*a*wt[k] for k, a in enumerate(moments)) % q

    frontier, counts = [(b, B)], []
    for h in range(1, L):
        counts.append(len(frontier))
        cand = []
        for m, s in frontier:
            assert p**(h-1) <= m < p**h and s % p**h == 0
            C = (s+p**h*blocks(m, h)) % Q
            for j in range(p):
                t = m*p+j
                # If k=h the constant p^h enters just at this step.
                # No such terminal integer in this frontier is in scope.
                assert t % 2 == 0 or t % 9 or t % 19 == 0 or isqrt(t)**2 != t
                if j:
                    C = (C+p**h*pow(w, t, Q)*pow(t, -1, Q)) % Q
                if C % p**(h+1) == 0:
                    cand.append((t, C))
        if not cand:
            return counts
        frontier = cand
    raise AssertionError("tree not exhausted")


def check_trees():
    for z, b, expect in (
            (7, 5, [1, 1, 2]), (17, 5, [1, 1]), (11, 10, [1]),
            (9, 10, [1, 3, 5, 3, 1, 1, 3, 2, 2, 3, 1])):
        counts = prefix_tree(z, b)
        assert counts == expect
        print("19 tree: root", z, "digit", b, "frontiers", counts)
    table = {(3, 1): 4, (1, 1): 7, (1, 3): 5, (1, 5): 7,
             (1, 7): 6, (1, 9): 7, (1, 11): 3}
    for (a, b), s in table.items():
        assert ord257(17*pow(19, b-3*a, 257)) == 2**s
    print("s for each odd pair:", table)


def small_exponent():
    p, n, z = 1459, 9*257**2, 366
    assert ord257(p) == 256 and p < n < p**2 and n//p == 407
    assert [x for x in range(2, p)
            if pow(x, 9, p) == 1 and test_hit(p, n//p, x)] == [z]
    assert pow(z, 3, p) != 1
    w = pow(z, p, p**2)
    assert w % p == z and pow(w, p, p**2) == w
    # Actual p F_n(w), with the constant p included.
    C = p + sum(pow(w, i, p**2)*pow(i, -1, p**2) for i in range(1, n//p+1))
    C += p*sum(pow(z, i, p)*pow(i, -1, p) for i in range(1, n+1) if i % p)
    assert C % p**2 == 114*p
    print("e=1: p=1459, tame valuations (0, 1); unit 114 at root 366")


if __name__ == "__main__":
    check_constants()
    check_joint_cells()
    check_trees()
    small_exponent()
