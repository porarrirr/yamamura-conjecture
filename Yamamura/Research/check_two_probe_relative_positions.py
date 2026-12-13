#!/usr/bin/env python3
"""Exact q=7 controls for the two-probe alignment test."""

from math import gcd, isqrt, lcm
from time import monotonic
from sympy import Poly, Symbol, cyclotomic_poly, interpolate

L = lcm(*range(1, 50))


def cyclic(a, b):
    n = len(a)
    c = [0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[(i+j) % n] += x*y
    return c


def shift(a, u):
    n = len(a)
    b = [0]*n
    for i,x in enumerate(a):
        b[i*u % n] = x
    return b


def project(c, level):
    n = 7**level
    a = [0]*n
    a[0] = c*L
    for j in range(1, 50):
        a[j % n] += L//j
    if level == 2:
        b = [1]+[0]*(n-1)
        for j in range(7):
            b = cyclic(b, shift(a, 1+7*j))
        assert all(b[i] == b[i % 7] for i in range(49) if i % 7)
        a = b[::7]
    b = [1]+[0]*6
    for h in (1, 2, 4):
        b = cyclic(b, shift(a, h))
    assert b[1] == b[2] == b[4] and b[3] == b[5] == b[6]
    # eta = (-1+sqrt(-7))/2 is the quadratic Gauss period.
    return b[0]-b[3], b[1]-b[3]


def conj(a):
    x,y = a
    return x-y, -y


def product(a, b):
    x,y = a
    z,w = b
    return x*z-2*y*w, x*w+y*z-y*w


def norm(a):
    x,y = a
    n = x*x-x*y+2*y*y
    assert product(a, conj(a)) == (n, 0)
    return n


def content(a):
    return gcd(*a)


def primitive(a):
    t = content(a)
    return a[0]//t, a[1]//t


def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    b = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                b = -b
        if a % 4 == n % 4 == 3:
            b = -b
        a,n = n % a,a
    assert n == 1
    return b


def two_positions(a, b):
    assert content(a) == content(b) == 1
    d0 = content(product(a, conj(b)))
    d1 = content(product(a, b))
    assert gcd(d0, d1) == 1 and d0*d1 == gcd(norm(a), norm(b))

    def angular(d):
        if d == 1:
            return (1,1)
        eta = -a[0]*pow(a[1], -1, d) % d
        assert (eta*eta+eta+2) % d == 0
        return jacobi(eta+1, d), jacobi(2*eta+1, d)

    return d0,d1,angular(d0),angular(d1)


def checks(a, b):
    ca,cb = content(a),content(b)
    d0,d1,x,y = two_positions(primitive(a), primitive(b))
    actual_a = jacobi(2, ca), -jacobi(7, ca)
    actual_b = jacobi(2, cb), jacobi(7, cb)
    rhs_a = x[0]*y[0], x[1]*y[1]
    rhs_b = rhs_a[0]*jacobi(2, d1), rhs_a[1]*jacobi(7, d1)
    return d0,d1,tuple(actual_a[i] == rhs_a[i] and actual_b[i] == rhs_b[i]
                       for i in range(2))


def exact_control(c, expected_content, expected_signs):
    a,b = project(c, 1),project(c, 2)
    x = Symbol("X")
    A = Poly.from_list([L//j for j in range(49, 0, -1)]+[c*L], x)
    R,S = (int(Poly(cyclotomic_poly(i, x), x).resultant(A)) for i in (7,49))
    assert (R,S) == (norm(a),norm(b))
    assert tuple(t % 8 for t in a) == (1,0)
    assert tuple(t % 8 for t in b) == (7,0)
    assert tuple(t % 7 for t in a) == tuple(t % 7 for t in b) == (6,0)
    assert (content(a),content(b)) == expected_content
    assert checks(a,b) == (1,1,expected_signs)
    assert gcd(R,S) == 1
    if c != 1:
        p = 278814803
        assert all(p % j for j in range(2, isqrt(p)+1))
        assert R % p == 0 and R//p % p == 267330824 and S % p == 70757014
        aa = primitive(a)
        eta = -aa[0]*pow(aa[1], -1, p) % p
        assert eta == 18277041 and jacobi(eta+1,p) == -1
    print(f"c={c}: content={expected_content}, overlap=(1,1), pi/tau pass={expected_signs}")


def progression_certificate():
    x = Symbol("C")
    polys = []
    for level,degree in ((1,3),(2,21)):
        vals = [project(c, level) for c in range(degree+1)]
        polys.extend(Poly(interpolate([(j, a[i]) for j,a in enumerate(vals)], x), x)
                     for i in range(2))
    a,b,c,d = polys
    R,S = a*a-a*b+2*b*b, c*c-c*d+2*d*d

    def nonzero_mod97(f, g):
        F,G = Poly(f,x,modulus=97),Poly(g,x,modulus=97)
        assert (F.degree(),G.degree()) == (f.degree(),g.degree())
        return int(F.resultant(G)) % 97

    assert [nonzero_mod97(*pair) for pair in ((a,b),(c,d),(R,S))] == [20,13,42]


def main():
    start = monotonic()
    exact_control(1, (1,1), (True,False))
    exact_control(1430963003, (1732051147,1), (False,True))

    progression_certificate()

    # An algebraic alignment control, not a harmonic projection.
    x,y = (15,4),(13,28)
    assert norm(x) == 197 and norm(y) == 1373
    a,b = product(x,y),product(x,conj(y))
    assert norm(a) == norm(b)
    assert two_positions(a,b) == (197,1373,(-1,1),(1,-1))
    assert jacobi(2,1373) == -1 and jacobi(7,1373) == 1
    print("split alignment control: residues 5 and 5; pi changes, tau stays")
    print(f"Exact replay: {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
