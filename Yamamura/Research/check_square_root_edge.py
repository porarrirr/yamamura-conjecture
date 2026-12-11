"""Replay SquareRootEdge: exact rational identities and finite-field controls."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction

import sympy as sp

x = sp.Symbol("x")
K = {3: x*x + 3*x/2 + 3, 4: x**3 + 4*x*x/3 + 2*x + 4}
S9 = sum(x**j for j in range(9))
D4 = -sp.Rational(8176, 27)
C0 = sp.Rational(203832571, 6561)
C3 = sp.Rational(1451327, 45)
CT = (802624*x*x - 2804592*x + 572396043)/18225
CT_NORM = sp.Rational(278775892608825295892209, 8968066875)


def exact():
    f = K[4]
    assert sp.discriminant(f, x) == D4 and sp.Poly(f, x).is_irreducible
    assert sp.resultant(f, S9, x) == C0
    assert sp.resultant(f, 256-x**3, x)/((-4)**3*(-f.subs(x, 1))) == C3
    P, U = -4/x, -sp.Rational(4, 3)-x
    k = P**4
    a, b = sp.fraction(sp.cancel(S9*(1-k*U+k*k*P)/(1-U+P)))
    assert sp.rem(a-b*CT, f) == 0
    assert sp.resultant(f, CT, x) == CT_NORM
    for c in (C0, CT_NORM):
        assert sp.numer(c) % 103 == 0 and sp.numer(c) % 103**2 != 0
        assert sp.denom(c) % 103 != 0
    assert sp.denom(C3) % 5 == 0 and sp.denom(C3) % 25 != 0
    t0, t1 = 2, -sp.Rational(3, 2)
    for _ in range(8):
        t0, t1 = t1, -3*t1/2 - 3*t0
    assert (3**9 + 81**2 - 81*t1)/(81**2*K[3].subs(x, 1)) == sp.Rational(61, 256)


def modrat(q, p):
    t = Fraction(q)
    return t.numerator * pow(t.denominator, -1, p) % p


def poly(p, expr):
    z = sp.Poly(expr, x)
    return sp.Poly.from_list([modrat(c, p) for c in z.all_coeffs()], x, modulus=p)


def powpoly(f, e, g):
    r = poly(int(g.get_modulus()), 1)
    while e:
        if e & 1:
            r = (r*f).rem(g)
        e >>= 1
        f = (f*f).rem(g)
    return r


def harmonic(b):
    return K[b] if b in K else sum(sp.Rational(b, j)*x**(j-1) for j in range(1, b+1))


def actual(p, n, b):
    g = poly(p, harmonic(b))
    X = poly(p, x)
    if g.eval(1) % p:
        return int(g.resultant(powpoly(X, n, g)-1)) * pow(
            int(g.eval(1))*(-1)**g.degree(), -1, p) % p
    # Polynomial geometric sum, valid even at harmonic root 1.
    def pair(k):
        if not k:
            return poly(p, 1), poly(p, 0)
        a, v = pair(k//2)
        a2 = (a*a).rem(g)
        v2 = ((a+1)*v).rem(g)
        return ((a2*X).rem(g), (v2+a2).rem(g)) if k % 2 else (a2, v2)
    return int(g.resultant(pair(n)[1])) % p


def by_type(p, m, b):
    if b == 3:
        inert = pow((-39) % p, (p-1)//2, p) == p-1
        return ("inert", modrat(sp.Rational(61, 256), p)) if inert and m % 2 else ("id", 1)
    _, fs = poly(p, K[4]).factor_list()
    ds = sorted(f.degree() for f, _ in fs)
    assert ds in ([1, 1, 1], [1, 2], [3])
    if ds == [1, 1, 1] or ds == [1, 2] and not m % 2 or ds == [3] and not m % 3:
        return "id", modrat(C0, p)
    if ds == [3]:
        return "cycle", modrat(C3, p)
    f = next(f for f, _ in fs if f.degree() == 1)
    root = -int(f.TC()) * pow(int(f.LC()), -1, p) % p
    c = sum(modrat(co, p)*pow(root, j, p) for (j,), co in sp.Poly(CT, x).terms()) % p
    return "swap", c


def dense_original(p, n, m):
    """No harmonic reduction: enumerate each original scaled coefficient."""
    from sympy.polys.galoistools import gf_rem
    from sympy.polys.domains import ZZ
    P = p**(2*m)
    g = [1]*n
    rev = []
    for j in range(n, 0, -1):
        a, c = 0, j
        while c % p == 0:
            a, c = a+1, c//p
        assert a <= 2*m
        rev.append(pow(p, 2*m-a, p) * pow(c, -1, p) % p)
    rev.append(0)
    first = next(i for i, z in enumerate(rev) if z)
    f, h, c = g, rev[first:], 1
    while len(h) > 1:
        r = gf_rem(f, h, p, ZZ)
        if not r:
            return 0
        d, e = len(f)-1, len(h)-1
        c = c * (-1)**(d*e % 2) * pow(int(h[0]), d+1-len(r), p) % p
        f, h = h, r
    return c * pow(int(h[0]), len(f)-1, p) % p


def q3(n):
    return 6*(1 << (n.bit_length()-1)) <= 4*n < 7*(1 << (n.bit_length()-1))


def interval_controls():
    counts, signs, zeros = Counter(), {}, []
    for q in sp.primerange(19, 480):
        n = q*q
        for p in sp.primerange(17, q):
            b = n//(p*p)
            if b not in (3, 4) or p in (73,):
                continue
            v = actual(p, n, b)
            assert v != 0, (q, p, b)
            euler = pow(v, (p-1)//2, p)
            counts[b] += 1
            if (b, euler == p-1) not in signs and q3(n):
                signs[b, euler == p-1] = (q, p, v)
    for s in range(33, 282, 2):
        if sp.isprime(s):
            continue
        n = s*s
        for p in sp.primerange(17, s):
            b = n//(p*p)
            if b not in (3, 4) or p == 73:
                continue
            v = actual(p, n, b)
            counts["composite"] += 1
            if v:
                continue
            g = poly(p, K[b])
            factors = [f for f, _ in g.factor_list()[1]]
            for f in factors:
                X = poly(p, x)
                if not (powpoly(X, n, f)-1).rem(f).is_zero:
                    continue
                if f.degree() == 3:
                    d = next(d for d in sp.divisors(n) if pow(-4, d, p) == 1)
                    assert (p-1) % d == 0 and d > 1
                else:
                    d = next(d for d in sp.divisors(n)
                             if (powpoly(X, d, f)-1).rem(f).is_zero)
                    assert (p*p-1) % d == 0 and d > 1
                zeros.append((s, p, b, f.degree(), d))
    print("whole-band control counts", counts)
    print("actual composite zero charges", len(zeros), "first five", zeros[:5])
    print("Q3 signs despite nonzero", sorted(signs.items()))
    assert len(signs) == 4


def selector_failure():
    n = 83**2
    assert q3(n)
    ps = [(p, n//(p*p)) for p in sp.primerange(7, 83) if n//(p*p) in (3, 4)]
    assert ps == [(41, 4), (43, 3), (47, 3)]
    for (p, b), root in zip(ps, (19, 1, 5), strict=True):
        assert actual(p, n, b) == root*root % p
    p = 2339
    assert n//p == 2 and sp.isprime(p) and actual(p, n, 2) == 1443
    assert pow(1443, (p-1)//2, p) == p-1
    print("n=83^2 full Bands 3/4 miss; depth-1 Band 2 p=2339 rescue")


def fixed_band_controls():
    tested = 0
    zero_charges = 0
    for p in (13, 19, 37, 61):
        for e in (1, 2, 3, 4):
            for b in range(2, 10):
                # Choose the first odd root near the center of the band.
                s = sp.integer_nthroot((2*b+1)*p**e//2, 2)[0] | 1
                n = s*s
                if n//p**e != b or s % p == 0:
                    continue
                tested += 1
                if actual(p, n, b):
                    continue
                g = poly(p, harmonic(b))
                for f, _ in g.factor_list()[1]:
                    X = poly(p, x)
                    if not f.eval(1) % p or not (powpoly(X, n, f)-1).rem(f).is_zero:
                        continue
                    d = next(d for d in sp.divisors(n)
                             if (powpoly(X, d, f)-1).rem(f).is_zero)
                    assert d > 1 and (p**f.degree()-1) % d == 0
                    assert int(g.resultant(powpoly(X, d, g)-1)) % p == 0
                    zero_charges += 1
    print("fixed-band/depth controls", tested, "zero charges", zero_charges)


def main(limit):
    exact()
    cnt = Counter()
    anchors, paired = {}, None
    for p in sp.primerange(7, limit+1):
        if p in (7, 11, 13, 73):
            continue
        for m in range(1, 7):
            for b, h in [(3, -1), (4, 1)]:
                s = 2*p**m+h
                n = s*s
                assert n//p**(2*m) == b
                typ, v = by_type(p, m, b)
                assert v == actual(p, n, b), (p, m, b, v)
                cnt[b, typ] += 1
                if q3(n) and pow(v, (p-1)//2, p) == p-1:
                    anchors.setdefault((b, typ), (p, m, s, v))
                    if b == 4 and m == 1 and paired is None:
                        t = (2*p-1)**2
                        v0 = actual(p, t, 3)
                        if q3(t) and (n.bit_length() == t.bit_length()
                                      and pow(v0, (p-1)//2, p) == p-1):
                            paired = p, 2*p-1, 2*p+1, v0, v
    for p in (7, 17, 19):
        for b, h in [(3, -1), (4, 1)]:
            n = (2*p+h)**2
            assert dense_original(p, n, 1) == actual(p, n, b)*pow(b, 1-n, p) % p
    print("rational identities pass; dense original controls 6")
    print("finite-field counts", sorted(cnt.items()), "total", sum(cnt.values()))
    print("first Q3 negative anchors", sorted(anchors.items()))
    print("paired same-block Q3 depth-2 anchor", paired)
    assert len(anchors) == 4 and paired is not None
    interval_controls()
    fixed_band_controls()
    selector_failure()


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=2000)
    main(parser.parse_args().limit)
