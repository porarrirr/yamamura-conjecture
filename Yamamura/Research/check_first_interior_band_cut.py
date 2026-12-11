"""Exact unbounded first-interior certificate, plus small and strict-Q3 controls."""
from functools import reduce
from math import gcd, lcm
from time import monotonic
from resource import RUSAGE_SELF, getrusage

import sympy as sp
from sympy.polys.matrices import DomainMatrix

q, j, Y = sp.symbols("q j Y")
# (t deficit k, r deficit d, whether to use the short block),
# followed by the common polynomial's factor powers and the resultant gcd's factorization.
CASES = (
    (3, 1, False, (2, 5, 3, 1, 0, 0, 1, 2),
     {2: 89, 3: 49, 5: 19, 17: 1, 103: 1, 131: 1, 1567: 1},
     {103: 4, 131: 4, 1567: 4}),
    (5, 1, False, (2, 3, 4, 1, 0, 0, 1, 2),
     {2: 126, 3: 54, 5: 20, 7: 7, 416881: 1}, {416881: 4}),
    (5, 2, False, (2, 3, 7, 5, 2, 1, 1, 3),
     {2: 243, 3: 260, 5: 67, 7: 32, 11: 2, 13: 2, 17: 1, 19: 1,
      67: 1, 28880069: 1}, {67: 6, 28880069: 6}),
    (5, 3, True, (0, 2, 5, 3, 1, 0, 0, 2),
     {2: 101, 3: 57, 5: 27, 7: 4, 17: 1, 61: 1, 137: 1}, {61: 5, 137: 5}),
)
SMALL = ((3, 11), (3, 12), (3, 13), (3, 14), (5, 23),
         (5, 26), (5, 27), (5, 28), (5, 29), (5, 30), (7, 46), (7, 50))
ANCHORS = ((8319, 118983887), (8445, 119881523),
           (8446, 119888635), (8447, 119895747))


def rational_poly(expr):
    return sp.Poly(expr, q, domain=sp.QQ)


def coefficients(lo, hi, root, m):
    """Coefficients of prod(1 - root(j) z) by power sums and Newton."""
    powers = [None] + [rational_poly(sp.summation(sp.expand(root**i), (j, lo, hi)))
                       for i in range(1, m + 1)]
    es = [rational_poly(1)]
    for i in range(1, m + 1):
        es.append(-sum((es[i-v] * powers[v] for v in range(1, i+1)),
                       rational_poly(0)).mul_ground(sp.Rational(1, i)))
    for f in es:
        den = int(f.clear_denoms()[0])
        for prime in sp.primerange(m+2):
            while den % prime == 0:
                den //= prime
        assert den == 1
    return es


def clipped_rows(t, b):
    rows = []
    for i in range(1, t+1):
        ds = list(range(i, b+1, t))
        L = lcm(*ds)
        rows.append(sp.Poly.from_list([L//d for d in reversed(ds)], Y, domain=sp.ZZ))
    return rows


def check_small(t, b):
    rows = clipped_rows(t, b)
    R = reduce(gcd, (int(rows[0].resultant(f)) for f in rows[1:]))
    assert R > 0
    for p in sp.primerange(b+1):
        while R % p == 0:
            R //= p
    assert R == 1
    print("small", t, b, "no rough resultant factor")


def check_symbolic(k, d, short, exponents, factors, rough_roots):
    t, r = 2*q-k, q-d
    a, c = (q-1, k-1-d) if short else (q, d)
    lo, hi = (r+1, t) if short else (1, r)
    N, K = 2*c+4, t*(a+1)
    m = N+1
    P = coefficients(lo, hi, j, m)
    Q = coefficients(lo, hi, j-t, m)
    V = coefficients(1, a, -t*j, m)

    def z(A, i):
        return A[i] if i >= 0 else rational_poly(0)

    M = [[z(P, i-g) + K*z(P, i-g-1) for g in range(c+1)]
         + [sum((z(Q, i-g-l)*sp.binomial(c-g, l)*t**l for l in range(c-g+1)),
                rational_poly(0)) for g in range(c+1)]
         + [z(V, i), z(V, i-1)] for i in range(m+1)]
    index_sets = [tuple(range(N)), tuple(range(N-1))+(N,),
                  tuple(range(N-1))+(N+1,), tuple(range(N-2))+(N-1, N),
                  tuple(range(N-2))+(N-1, N+1)]
    G = rational_poly(sp.prod(base**exp for base, exp in
                      zip([q, q-1, q-2, q-3, q-4, q-5, q+1, t], exponents)))
    es = []
    for ix in index_sets:
        A = DomainMatrix.from_Matrix(sp.Matrix(
            [[f.as_expr() for f in M[i]] for i in ix])).convert_to(sp.QQ.poly_ring(q))
        D = rational_poly(A.det().as_expr())
        scale, E = D.exquo(G).clear_denoms(convert=True)
        assert G * E == D * scale
        for prime in sp.primerange(m+2):
            while scale % prime == 0:
                scale //= prime
        assert scale == 1
        es.append(E)
    R = reduce(gcd, (int(es[0].resultant(E)) for E in es[1:]))
    assert R == sp.prod(prime**power for prime, power in factors.items())
    assert all(sp.isprime(prime) for prime in factors)
    qmin = k+1  # q<t is equivalent to q>k.
    bmin = (2*qmin-k)*qmin + qmin-d
    assert {prime for prime in factors if prime > bmin} == set(rough_roots)
    for prime, root in rough_roots.items():
        H = reduce(lambda a, b: a.gcd(b), (sp.Poly(E, modulus=prime) for E in es))
        assert H == sp.Poly(q-root, q, modulus=prime)
        # Characteristic p>b>q: reduction modulo p is injective on candidate q.
        assert root < qmin or ((2*root-k), (2*root-k)*root+root-d) in SMALL
    print("symbolic", k, d, "short" if short else "long", "gcd prime support", list(factors),
          "rough roots", rough_roots)


def check_anchors():
    p, t = 11939, 127
    assert sp.isprime(p) and sp.isprime(t)
    assert p % t == 1 and p % (t*t) != 1 and pow(p, t, t*t) == 1
    phi = sp.Poly.from_list([1]*t, Y, modulus=p)
    for b, s in ANCHORS:
        n = s*s
        assert s % 2 == 1 and s % t == 0 and s % (t*t) != 0
        assert 6*2**53 <= 4*n < 7*2**53 and b*p**3 <= n < (b+1)*p**3
        assert b < p
        # As the whole d=t^2 conductor is in this sector, y must be primitive t-torsion.
        assert sp.Poly(clipped_rows(t, b)[0], modulus=p).gcd(phi).is_one
        print("strict Q3", b, s, "first-row cyclotomic gcd 1")


def main():
    start = monotonic()
    for case in CASES:
        check_symbolic(*case)
    for t, b in SMALL:
        check_small(t, b)
    check_anchors()
    print(f"PASS: {monotonic()-start:.2f} s, {getrusage(RUSAGE_SELF).ru_maxrss} KiB peak RSS")


if __name__ == "__main__":
    main()
