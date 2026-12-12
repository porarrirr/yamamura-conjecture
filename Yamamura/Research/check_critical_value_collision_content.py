"""Exact controls for the critical-value collision-content reduction."""
import math
import random
import sympy as sp

X, T = sp.symbols('X T')


def valuation(a, p):
    assert a != 0
    a = abs(int(a))
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def content(poly):
    return math.gcd(*(int(c) for c in poly.all_coeffs()))


def collision(A, B):
    return sp.Poly(math.prod(a-T*b for a in A for b in B), T)


def critical_char(G, H):
    # Matrix of multiplication by G on Z[X]/H, in the power basis.
    cur = G.rem(H)
    cols = []
    for _ in range(H.degree()):
        cols.append([int(cur.nth(i)) for i in range(H.degree())])
        cur = (cur * sp.Poly(X, X)).rem(H)
    return sp.Poly(sp.Matrix(cols).T.charpoly(T).as_expr(), T)


def twist_resultant(A, B, j):
    # Monic characteristic polynomial with roots j*b.
    Bj = sp.Poly.from_list([int(c)*j**i for i,c in enumerate(B.all_coeffs())], T)
    return int(A.resultant(Bj))


def controls():
    rng = random.Random(260)
    for _ in range(100):
        A = [rng.randrange(1, 100) for _ in range(rng.randrange(1, 5))]
        B = [rng.randrange(1, 100) for _ in range(rng.randrange(1, 5))]
        C = collision(A,B)
        c = content(C)
        assert c == math.prod(math.gcd(a,b) for a in A for b in B)
        assert c % math.gcd(math.prod(A), math.prod(B)) == 0
        for p in [2,3,5,7,11]:
            assert valuation(c,p) == sum(min(valuation(a,p),valuation(b,p)) for a in A for b in B)
    # Nonzero-value collision at p=5 in one specialization, removed by a second twist.
    C = collision([5,2],[3,7]); assert int(C.eval(1)) % 5 == 0
    assert int(C.eval(2)) % 5 != 0 and content(C) == 1
    # Unequal depth, nonsquare factors with square total: the budget must not reject this.
    C = collision([3,9],[3,1]); assert content(C) == 9
    assert math.prod([3,9,3,1]) == 81
    print('100 exact split-product controls; 500 valuation identities; two explicit controls PASS')


def harmonic_controls():
    for n, d in [(25,5),(49,7),(81,3)]:
        L = math.lcm(*range(1,n+1))
        G = sp.Poly(L+sum(L//k*X**k for k in range(1,n+1)), X)
        HA = sp.Poly(sp.cyclotomic_poly(d,X),X)
        H = sp.Poly(sum(X**k for k in range(n)),X)
        HB = H.exquo(HA)
        A, B = critical_char(G, HA), critical_char(G, HB)
        ra = abs(int(A.TC()))
        assert ra == int(HA.resultant(G)) and ra > 0
        assert abs(int(B.TC())) == int(HB.resultant(G))
        cross = abs(twist_resultant(A,B,1))
        base = abs(int(HA.resultant(HB)))
        assert cross % base == 0
        J = cross//base
        assert J % 2 == 1
        assert math.gcd(ra,cross) == 1
        assert math.isqrt(ra)**2 != ra
        assert math.gcd(ra,abs(twist_resultant(A,B,2))) == 1
        print(f'n={n}, d={d}, bits(R)={ra.bit_length()}, base={base}, gcd(R,cross)=1, nonsquare PASS')


def actual_split_false_positive():
    # #234 already certifies the unique zero and odd valuation at this prime.
    # Here test the different claim: every scalar twist can give a false collision.
    n, p, w = 441, 883, -2 % 883
    assert sp.isprime(p) and sp.n_order(w,p) == n
    L = math.lcm(*range(1,n+1)) % p
    coeff = [L] + [L*pow(k,-1,p)%p for k in range(1,n+1)]
    by = {}
    for j in range(1,n):
        z = pow(w,j,p)
        a = 0
        for c in reversed(coeff):
            a = (a*z+c)%p
        d = n//math.gcd(n,j)
        by.setdefault(d,[]).append((j,a))
    assert [(d,j) for d, vals in by.items() for j,a in vals if a==0] == [(441,404)]
    A = {a for _,a in by[441]}
    B = {a for _,a in by[49]}
    assert 0 not in B
    # Every t mod p occurs as a/b: C(t)=0 in F_p, but C(T) is nonzero.
    ratios = {a*pow(b,-1,p)%p for a in A for b in B}
    assert ratios == set(range(p))
    assert len(by[441])*len(by[49]) == 10584
    B3 = {a for _,a in by[3]}
    assert A & B3 == {587}
    assert not (A & {3*b%p for b in B3})
    print('n=441 p=883: orders 441,49 have every scalar-twist collision but no content collision; orders 441,3 separated by twist 3 PASS')


if __name__ == '__main__':
    controls()
    harmonic_controls()
    actual_split_false_positive()
