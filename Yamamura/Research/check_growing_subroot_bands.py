"""Independent product boxes, cyclic sectors and actual normalized resultants."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from time import monotonic

import sympy as sp

x = sp.Symbol("x")


def q3(n):
    t = 1 << (n.bit_length() - 1)
    return 6*t <= 4*n < 7*t


def band(n, p):
    e, pp = 0, 1
    while pp*p <= n:
        e, pp = e+1, pp*p
    return e, n//pp


def harmonic(p, b):
    return sp.Poly.from_list([b*pow(i, -1, p) % p for i in range(b, 0, -1)], x, modulus=p)


def power_sum(n, h):
    """Both x^n and S_n, including evaluations at x=1."""
    u, v, g = (sp.Poly(i, x, modulus=int(h.get_modulus())) for i in (1, 0, x))
    for bit in bin(n)[2:]:
        v = ((1+u)*v).rem(h)
        u = (u*u).rem(h)
        if bit == "1":
            v = (v+u).rem(h)
            u = (u*g).rem(h)
    return u, v


def probe(s, p):
    n = s*s
    e, b = band(n, p)
    if b == 1:
        return e, b, 1, []
    h = harmonic(p, b)
    _, g = power_sum(n, h)
    v = int(h.resultant(g)) % p
    if v:
        return e, b, v, []
    # Descend over the divisors: p not dividing n makes x^n-1 squarefree.
    orders = []
    for f, _ in h.gcd(g).factor_list()[1]:
        r = f.degree()
        d = next(d for d in sp.divisors(n) if power_sum(d, f)[1].is_zero)
        assert d > 1 and pow(p, r, d) == 1
        for a, j in sp.factorint(d).items():
            m = a**j
            assert sp.n_order(p, m) <= r
        orders.append((d, r))
    assert sum(r for _, r in orders) == h.gcd(g).degree()
    return e, b, v, orders


def boxes(limit):
    """Enumerate actual products and their exact residue/quotient boxes."""
    controls = Counter()
    for ell in sp.primerange(5, limit+1):
        for a in (1, 2, 3):
            m = ell**a
            for X in (3, 7, 15, 24, 36, 51, 73, 111):
                P = [p for p in sp.primerange(X, 2*X) if p != ell]
                by_order = {}
                for p in P:
                    f = int(sp.n_order(p, m))
                    by_order.setdefault(f, []).append(p)
                for f, ps in by_order.items():
                    assert len(ps) <= f*((2*X)//m+1)
                    for t in (2, 3, 4):
                        assert comb(len(ps), t) <= f*((2*X)**t//m+1)
                        counts, seen = Counter(), set()
                        for pack in combinations(ps, t):
                            value = prod(pack)
                            r, i = value % m, value//m
                            assert pow(r, f, m) == 1
                            assert (r, i) not in seen
                            seen.add((r, i))
                            counts[r] += 1
                        assert len(counts) <= f
                        assert max(counts.values(), default=0) <= (2*X)**t//m+1
                        controls["boxes"] += 1
                        controls["products"] += len(seen)
    return controls


def dense_source(s, p):
    """Use all original coefficients; Euclidean resultant independent of K."""
    from sympy.polys.galoistools import gf_rem
    from sympy.polys.domains import ZZ
    n = s*s
    e, b = band(n, p)
    rev = []
    for k in range(n, 0, -1):
        j, a = k, 0
        while j % p == 0:
            j //= p
            a += 1
        rev.append(pow(p, e-a, p)*pow(j, -1, p) % p)
    rev.append(0)
    f, h, c = [1]*n, rev[next(i for i, z in enumerate(rev) if z):], 1
    while len(h) > 1:
        r = gf_rem(f, h, p, ZZ)
        if not r:
            return 0
        d, k = len(f)-1, len(h)-1
        c = c*(-1)**(d*k % 2)*pow(int(h[0]), d+1-len(r), p) % p
        f, h = h, r
    return c*pow(int(h[0]), len(f)-1, p) % p


def actual_checks(limit):
    counts, examples, sign = Counter(), {}, {}
    for q in sp.primerange(5, limit+1):
        n = q*q
        for p in sp.primerange(3, 2*q):
            if p == q:
                continue
            e, b = band(n, p)
            # Below the root test complete intervals for the smaller inputs.
            # Above it, avoid the largest quotients except a small dense panel.
            if p > q and q > 65 and p not in list(sp.primerange(q+1, q+22))[:2]:
                continue
            if q > 95 and p < q and b > 35 and sp.n_order(p, q) >= b:
                # This is a theorem-predicted nonzero, not an actual control.
                counts["skipped"] += 1
                continue
            e, b, v, d = probe(q, p)
            counts["below" if p < q else "above"] += 1
            if d:
                counts["zero"] += 1
                for j, r in d:
                    examples.setdefault(("below" if p < q else "above", j == n),
                                        (q, p, e, b, j, r))
            elif q3(n):
                neg = pow(v, (p-1)//2, p) == p-1
                sign.setdefault((p < q, neg), (q, p, e, b, v))
    for s in (21, 57, 87, 105, 119, 125, 135, 169, 243, 289):
        for p in sp.primerange(7, s):
            if s % p == 0:
                continue
            e, b, v, d = probe(s, p)
            counts["composite"] += 1
            counts["composite zero"] += bool(d)
            if d:
                examples.setdefault(("composite", True), (s, p, e, b, d))
    for s, p in [(5, 3), (7, 3), (9, 5), (11, 7), (13, 17), (13, 5), (17, 7), (21, 13)]:
        _, b, v, _ = probe(s, p)
        assert dense_source(s, p) == v*pow(b, 1-s*s, p) % p
    return counts, examples, sign


def compounds(b):
 k=b-1
 c=[Q(1)]+[Q(b,b-j) for j in range(1,k+1)]
 maxdeg=max(comb(k,f)*f for f in range(1,k+1))
 ps=[Q(k)]
 for j in range(1,maxdeg+1):
  v=sum(c[i]*ps[j-i] for i in range(1,min(k,j-1)+1))
  if j<=k: v+=j*c[j]
  ps.append(-v)
 def es(a,f):
  e=[Q(1)]
  for j in range(1,f+1):
   e.append(sum((-1)**(i-1)*e[j-i]*ps[a*i] for i in range(1,j+1))/j)
  return e[-1]
 out={}
 for f in range(1,k+1):
  l=comb(k,f)
  p=[Q(0)]+[es(j,f) for j in range(1,l+1)]
  cs=[Q(1)]
  for j in range(1,l+1):
   cs.append(-sum(cs[i]*p[j-i] for i in range(j))/j)
  out[f]=sum(cs)
 return out


def exterior_det(b, f):
    """Independent det(1 - wedge^f companion(K_b))."""
    k = b-1
    C = sp.zeros(k)
    for j in range(k-1):
        C[j+1, j] = 1
    for j in range(k):
        C[j, k-1] = -sp.Rational(b, j+1)
    inds = list(combinations(range(k), f))
    M = sp.eye(len(inds))
    for i, I in enumerate(inds):
        for j, J in enumerate(inds):
            M[i, j] -= C.extract(I, J).det()
    return Q(M.det())


def trial_prime(p):
    from math import isqrt
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def checked_factors(a):
    fs = sp.factorint(a)
    assert prod(p**j for p, j in fs.items()) == a
    assert all(trial_prime(p) for p in fs)
    return fs


def certify_factorization(H, p):
    unit, fs = H.factor_list()
    check = sp.Poly(unit, x, modulus=p)
    for F, multiplicity in fs:
        check *= F**multiplicity
        d = F.degree()
        X = sp.Poly(x, x, modulus=p).rem(F)
        assert power_sum(p**d, F)[0] == X
        for ell in checked_factors(d):
            assert F.gcd(power_sum(p**(d//ell), F)[0] - X).degree() == 0
    assert check == H
    return fs


def exact_small_bands():
    checks, candidates, norm_one, hits = 0, 0, 0, []
    for b in range(4, 8):
        for f, value in compounds(b).items():
            if f < 3:
                continue
            assert value and value == exterior_det(b, f)
            checks += 1
            for p in checked_factors(abs(value.numerator)):
                if p <= b:
                    continue
                candidates += 1
                for h, _ in certify_factorization(harmonic(p, b), p):
                    if h.degree() != f or int(h.TC())*(-1)**f % p != 1:
                        continue
                    norm_one += 1
                    M = (p**f-1)//(p-1)
                    for q in checked_factors(M):
                        if q <= p:
                            continue
                        for d in (q, q*q):
                            if M % d == 0 and power_sum(d, h)[0].is_one:
                                actual_e, actual_b = band(q*q, p)
                                assert actual_b != b
                                hits.append((b, p, f, q, d, actual_e, actual_b))
    assert hits == [(7, 43, 5, 3500201, 3500201, 8, 1)]
    print("compound determinant controls, candidate p/b/f, norm-one factors",
          checks, candidates, norm_one)
    print("sole prime-order hit is in the wrong band", hits)


def odd_lift(q, p):
    n = q*q
    e, b = band(n, p)
    assert e == 1 and q3(n)
    H = harmonic(p, b)
    g = H.gcd(power_sum(n, H)[1])
    assert g.degree() == 1 and p == 2*q+1
    r = -int(g.TC()) % p
    assert r != 1 and pow(r, q, p) == 1 and trial_prime(q) and trial_prime(p)
    P = p*p
    r1 = (r-(pow(r, n, P)-1)*pow(n*pow(r, n-1, p), -1, p)) % P
    assert pow(r1, n, P) == 1
    A = p
    for j in range(1, n+1):
        w = 1 if j % p else 0
        k = j if w else j//p
        A = (A + pow(p, w, P)*pow(k, -1, P)*pow(r1, j, P)) % P
    assert A % p == 0
    dense = 0
    for j in range(n, 0, -1):
        k, a = j, 0
        while k % p == 0:
            k, a = k//p, a+1
        dense = (dense + pow(p, 1-a, P)*pow(k,-1,P))*r1 % P
    assert (dense+p) % P == A
    return (q, p, b, r, r1, A//p)


def main(box_limit, actual_limit):
    t = monotonic()
    print("product packing", boxes(box_limit), flush=True)
    counts, examples, signs = actual_checks(actual_limit)
    print("actual normalized resultants", counts)
    print("first zeros by sector", sorted(examples.items()))
    print("first Q3 signs by side", sorted(signs.items()))
    assert len(signs) == 4
    print("independent full scaled-polynomial resultants 8")
    exact_small_bands()
    lifts = [odd_lift(q, p) for q, p in [(29,59),(41,83),(83,167),(113,227),
                                               (233,467),(239,479)]]
    print("unique above-root singular lifts (q,p,b,r,r1,digit)", lifts)
    assert [row[-1] for row in lifts] == [9,15,55,105,26,259]
    q, p = 641, 1283
    assert trial_prime(q) and trial_prime(p) and q3(q*q)
    assert probe(q, p) == (1, 320, 803, [])
    assert pow(803, (p-1)//2, p) == p-1
    print("n=641^2, same edge p=1283 gives nonzero nonsquare unit 803")
    print(f"{monotonic()-t:.2f} s")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--box-limit", type=int, default=100)
    parser.add_argument("--actual-limit", type=int, default=173)
    args = parser.parse_args()
    main(args.box_limit, args.actual_limit)
