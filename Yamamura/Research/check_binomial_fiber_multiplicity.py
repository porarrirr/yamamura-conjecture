"""Exact binomial-fibre, derivative, and full angular controls for p>n."""
from math import factorial, gcd, prod
from resource import RUSAGE_SELF, getrusage
from time import monotonic

import sympy as sp

Y = sp.symbols("Y")


def poly(a, p):
    return sp.Poly.from_list(list(reversed(a)), Y, modulus=p)


def integration_coeffs(t, q, p):
    assert p > t*q and t >= 1
    return [pow((-1)**(t-1)*factorial(t-1), -1, p)] + [
        pow(prod(range(t*(j-1)+1, t*j+1)), -1, p) for j in range(1, q+1)
    ]


def row_coeffs(t, q, p):
    return [[1]+[pow(t*j, -1, p) for j in range(1, q+1)]] + [
        [pow(t*j+i, -1, p) for j in range(q)] for i in range(1, t)
    ]


def evaluate(a, x, p):
    s = 0
    for c in reversed(a):
        s = (s*x+c) % p
    return s


def valuation_at(a, p, maxdepth):
    k = 0
    while k < maxdepth and a % p == 0:
        k += 1
        a //= p
    return k


def jets(a, y, p, k):
    a = list(a)
    out = []
    for _ in range(k+1):
        out.append(evaluate(a, y, p))
        a = [i*a[i] % p for i in range(1, len(a))]
    return out


def gcd_checks():
    count = 0
    for t in range(1, 9):
        for q in range(2, 22):
            n = t*q
            for p in (int(sp.nextprime(n)), int(sp.nextprime(2*n))):
                c = integration_coeffs(t, q, p)
                torsion = poly([1]*q, p)
                rows = row_coeffs(t, q, p)
                common = torsion
                for r in rows:
                    common = common.gcd(poly(r, p))
                d = poly(c, p)
                # Differentiate in characteristic p, so the equality is in all residue extensions.
                multi = torsion
                for a in range(t+1):
                    multi = multi.gcd(d)
                    d = d.diff()
                assert common == multi and multi.gcd(d).is_one
                assert (t+1)*multi.degree() <= q
                # Check scalar diagonal operators on every monomial, including the constant.
                for i, row in enumerate(rows):
                    omitted = 0 if i == 0 else t-i
                    result = [c[j]*prod(t*j-k for k in range(t) if k!=omitted) % p
                              for j in range(q+1)]
                    assert result == (row if i==0 else [0]+row)
                assert all(c[j]*prod(t*j-k for k in range(t)) % p == bool(j)
                           for j in range(q+1))
                count += 1
    print(f"{count} extension-valid fibre/gcd and coefficient ledgers")


def actual_multiple_fibre():
    # In F31, -1 is a nonsquare, so X^2+1 is an actual irreducible fibre.
    t, q, p = 2, 8, 31
    assert sp.isprime(p) and pow(p-1, (p-1)//2, p)==p-1
    mod = p*p
    c = integration_coeffs(t, q, mod)
    j = jets(c, mod-1, mod, 3)
    R = [evaluate(a, mod-1, mod) for a in row_coeffs(t, q, mod)]
    assert j == [279, 806, 403, 123] and R == [31, 651]
    assert [a % p for a in j] == [0, 0, 0, p-1]
    assert min(valuation_at(a,p,2) for a in j[:t+1]) == 1
    assert min(valuation_at(a,p,2) for a in R) == 1
    # Formula for the first nonzero derivative at a torsion fibre.
    y = p-1
    assert j[-1] % p == q*pow(pow(t*y,t,p)*(y-1),-1,p) % p
    print("positive control: n=16, p=31, y=-1, multiplicity exactly 3, valuation exactly 1")


def lift_controls():
    count = 0
    for t in range(1, 6):
        for q in range(2, 24):
            p = int(sp.nextprime(t*q))
            g = gcd(q, p-1)
            if g < 2:
                continue
            w = pow(int(sp.primitive_root(p)), (p-1)//g, p)
            for depth in (2, 3):
                mod = p**depth
                c = integration_coeffs(t, q, mod)
                rows = row_coeffs(t, q, mod)
                for j in range(1, g):
                    y = pow(pow(w, j, p), p**(depth-1), mod)
                    assert pow(y,q,mod)==1
                    val = min(valuation_at(evaluate(a,y,mod),p,depth) for a in rows)
                    vjet = min(valuation_at(a,p,depth) for a in jets(c,y,mod,t))
                    assert val == vjet
                    count += 1
    print(f"{count} exact valuation-transform controls modulo p^2 or p^3")


def modular_resultant(A, B, p):
    """Ordinary Euclidean resultant over the prime field (ascending coefficients)."""
    A, B = list(A), list(B)
    v = 1
    while A and A[-1] == 0:
        A.pop()
    while B and B[-1] == 0:
        B.pop()
    if not A or not B:
        return 0
    if len(A)<len(B):
        if (len(A)-1)*(len(B)-1)%2:
            v = p-1
        A, B = B, A
    while len(B)>1:
        m, n = len(A)-1, len(B)-1
        c = B[-1]
        inv = pow(c,-1,p)
        for i in range(m, n-1, -1):
            k = A[i]*inv % p
            if k:
                s = i-n
                for j in range(n):
                    A[s+j] = (A[s+j]-k*B[j]) % p
        A = A[:n]
        while A and not A[-1]:
            A.pop()
        if not A:
            return 0
        v = v*pow(c,m-len(A)+1,p) % p
        if m*n%2:
            v = (-v) % p
        A,B = B,A
    return v*pow(B[0],len(A)-1,p) % p


def mixed_square_anchor():
    n, p, t, q, f = 3249, 3251, 19, 171, 18
    K = n.bit_length()-1
    assert n==57**2 and p>n and sp.isprime(p) and 6*2**K<=4*n<7*2**K
    assert t*q==n and f<=q-t and f*(t+1)>q
    for d in (361,1083,3249):
        assert sp.n_order(p,d)==t*f and sp.n_order(p,d//t)==f

    F = [1]+[pow(i,-1,p) for i in range(1,n+1)]
    assert modular_resultant([1]*n,F,p) == 1648
    assert pow(1648,(p-1)//2,p) == p-1
    # Independent decomposition in actual conductor blocks, using direct folding.
    dres = []
    for d0 in sp.divisors(n)[1:]:
        d = int(d0)
        C = list(map(int, reversed(sp.Poly(sp.cyclotomic_poly(d,Y),Y).all_coeffs())))
        folded = [0]*d
        for i,a in enumerate(F):
            folded[i%d] = (folded[i%d]+a)%p
        if d < 200:
            r = int(poly(C,p).resultant(poly(folded,p)))%p
        else:
            r = modular_resultant(C,folded,p)
        dres.append(r)
    assert dres == [2531,1013,142,538,235,2814,2943,1188]
    assert prod(dres)%p == 1648
    # Direct compressed check: no primitive lower-conductor root survives the jets.
    G = poly(integration_coeffs(t,q,p),p)
    for d in (19,57,171):
        P = sp.Poly(sp.cyclotomic_poly(d,Y),Y,modulus=p)
        D = G
        for _ in range(t+1):
            P = P.gcd(D)
            if P.is_one:
                break
            D = D.diff()
        assert P.is_one
    print("57² at p=3251: three newly excluded nonsplit blocks; full unit 1648 is nonsquare")


if __name__ == "__main__":
    start = monotonic()
    gcd_checks()
    actual_multiple_fibre()
    lift_controls()
    mixed_square_anchor()
    print(f"PASS: {monotonic()-start:.2f} s, {getrusage(RUSAGE_SELF).ru_maxrss} KiB peak RSS")
