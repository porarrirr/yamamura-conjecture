"""Replay the actual large-prime divisor cut above conductor 189.

Requires python-flint 0.9 and SymPy 1.14. The degree-189 arithmetic is
adapted from PR #504, head e8d6a531e1a0af5315c2de75d66593b48d0e0d93.
Default: two small controls. --target enables the multi-minute exact run.
"""
from argparse import ArgumentParser
from math import isqrt
from time import monotonic

from flint import fmpq, fmpz, fmpz_poly, nmod_poly

START = monotonic()


def note(*args):
    print(round(monotonic() - START, 2), *args, flush=True)


def primes(bound):
    t = bytearray(b'\x01') * (bound+1)
    t[:2] = b'\x00\x00'
    for p in range(2, isqrt(bound)+1):
        if t[p]:
            t[p*p:bound+1:p] = b'\x00' * ((bound-p*p)//p+1)
    return (i for i, b in enumerate(t) if b)


def prodtree(L):
    while len(L) > 1:
        L = [L[i]*L[i+1] for i in range(0, len(L)-1, 2)] + L[len(L)//2*2:]
    return L[0] if L else fmpz(1)


def lcm_upto(n):
    factors = []
    for p in primes(n):
        k = p
        while k*p <= n:
            k *= p
        factors.append(fmpz(k))
    return prodtree(factors)


def harmonic_column(a, stop, width):
    count = (stop-1-a)//width+1
    if count <= 32:
        return sum((fmpq(1, j) for j in range(a, stop, width)), fmpq(0))
    m = a + width*(count//2)
    return harmonic_column(a, m, width) + harmonic_column(m, stop, width)


def harmonic_fold(n, d, D):
    out = [fmpz(0)] * d
    for a in range(1, d+1):
        s = harmonic_column(a, n+1, d)
        assert D % s.denominator == 0
        out[a % d] = (D // s.denominator) * s.numerator
    out[0] += D
    return out


def fold_from(A, d):
    assert len(A) % d == 0
    return fmpz_poly([sum(A[r::d], fmpz(0)) for r in range(d)])


def cubic_numerator_189(A):
    P=fmpz_poly.cyclotomic(63)
    P189=fmpz_poly.cyclotomic(189)
    w=fmpz_poly([0,1])
    Ax=fmpz_poly(A)%P189
    [a,b,c]=[fmpz_poly([Ax[i] for i in range(r,109,3)])%P for r in range(3)]
    def mul(x,y):return (x*y)%P
    def cube(x):return mul(mul(x,x),x)
    W=(cube(a)+mul(w,cube(b))+mul(w*w,cube(c))-3*mul(w,mul(a,mul(b,c))))%P
    note('norm to 63')
    def conjugate(Y,g):
     q=[fmpz(0)]*63
     for j in range(len(Y)):q[j*g%63]+=Y[j]
     return fmpz_poly(q)%P
    V=mul(W,conjugate(W,8));note('norm tau3')
    V=mul(V,conjugate(V,55));note('norm tau7')
    # K_63^P is the compositum E·Q(t), t=w^7+w^-7.
    # Its cubic norm over E uses a 3x3 determinant, not a degree-36 product.
    import sympy as s
    J=(1,2,4,8,16,31,32,47,55,59,61,62)
    eta=fmpz_poly([int(i in J) for i in range(63)])%P
    t=(w**7+w**56)%P
    ep=(fmpz_poly([1]),eta,mul(eta,eta))
    tp=(fmpz_poly([1]),t,mul(t,t))
    cols=[mul(ee,tt) for tt in tp for ee in ep]
    M=s.Matrix([[int(q[i]) for q in cols] for i in range(36)])
    I=M.T.rref()[1]
    Minv=M[list(I),:].inv()
    den=int(s.ilcm(*[x.q for x in Minv]))
    C=[[int(u*den) for u in row] for row in Minv.tolist()]
    coef=[sum((int(k)*V[i] for k,i in zip(row,I)),fmpz(0)) for row in C]
    assert sum((u*q for u,q in zip(coef,cols)),fmpz_poly())==den*V
    note('compressed odd field',den)
    Eeq=fmpz_poly([-28,-21,0,1])
    def em(x,y):return (x*y)%Eeq
    a,b,c=[fmpz_poly(coef[i:i+3]) for i in (0,3,6)]
    d=a+3*c
    u=3*b-c
    std=(em(a,em(d,d)-em(b,u))+
         em(c,em(b,d)-em(c,u))-
         em(b,em(b,b)-em(c,d)))%Eeq
    coef=std.coeffs()
    coef += [fmpz(0)]*(3-len(coef))
    den=den**3
    note('norm H via cubic determinant')
    return coef, den


def norm_189_integer(A, n):
    coef, den = cubic_numerator_189(A)
    P189 = fmpz_poly.cyclotomic(189)
    Ax = fmpz_poly(A) % P189
    eta3=fmpz_poly([-28,-21,0,1]);sigma2=fmpz_poly([14,1,-1])
    other=fmpz_poly([-14,-3,1])
    std=fmpz_poly(coef)
    # take numerators of conjugation with a scalar 4 for all three
    def evalq(Q):
     return (4*coef[0]+2*coef[1]*Q+coef[2]*Q*Q)%eta3
    e=[(std*4),evalq(other),evalq(sigma2)];note('E coordinates',den)
    # Scalar denom 4*den has primes at most n.  Work with numerators only.
    c1=((e[0]*e[1])%eta3)
    s2=(c1+e[2]*(e[0]+e[1]))%eta3
    norm=(c1*e[2])%eta3
    assert len(s2)==1 and len(norm)==1
    assert den==18**3 and n>=189 and norm[0]>0
    if n<=1000:
     assert fmpz_poly.cyclotomic(189).resultant(Ax)*(4*den)**3==norm[0]
    note('norm and cap input bits',norm[0].bit_length(),s2[0].bit_length())

    scale = (4*den)**3
    assert norm[0] % scale == 0
    return norm[0] // scale, s2[0]


def norm_seven(A, d):
    """Norm by the 7-element subgroup of Gal(Q(zeta_d)/Q(zeta_(d/7)))."""
    assert d % 49 == 0
    g = d//7
    P = fmpz_poly.cyclotomic(d)
    A %= P

    def conjugate(B, k):
        e = pow(1+g, k, d)
        a = [fmpz(0)] * d
        for j, u in enumerate(B.coeffs()):
            a[j*e % d] += u
        return fmpz_poly(a) % P

    block2 = (A * conjugate(A, 1)) % P
    block3 = (block2 * conjugate(A, 2)) % P
    block6 = (block3 * conjugate(block3, 3)) % P
    block7 = (block6 * conjugate(A, 6)) % P
    assert all(u == 0 for j, u in enumerate(block7.coeffs()) if j % 7)
    return fmpz_poly(block7.coeffs()[::7])


def small_core_norm(A, d):
    w = fmpz_poly([0, 1])
    while d % 9 == 0:
        # d -> g, extension x^3=w. The relative norm is cyclic cubic.
        g = d//3
        P = fmpz_poly.cyclotomic(g)
        A %= fmpz_poly.cyclotomic(d)
        a, b, c = [fmpz_poly(A.coeffs()[r::3]) % P for r in range(3)]

        def mul(v, z):
            return (v*z) % P

        def cube(v):
            return mul(mul(v, v), v)

        A = (cube(a) + mul(w, cube(b)) + mul(w*w, cube(c))
             - 3*mul(w, mul(a, mul(b, c)))) % P
        d = g
    while d % 49 == 0:
        A = norm_seven(A, d)
        d //= 7
    if d == 21:
        # x = eta w^5, eta = x^7, w = x^3, so 7+3*5 = 1 mod 21.
        a, b = [fmpz(0)] * 7, [fmpz(0)] * 7
        for i, c in enumerate(A.coeffs()):
            j = (5*i) % 7
            if i % 3 == 0:
                a[j] += c
            elif i % 3 == 1:
                b[j] += c
            else:
                a[j] -= c
                b[j] -= c
        P = fmpz_poly.cyclotomic(7)
        a, b = fmpz_poly(a) % P, fmpz_poly(b) % P
        A, d = (a*a - a*b + b*b) % P, 7
    if d == 7:
        P = fmpz_poly.cyclotomic(7)
        A %= P

        def permute(B, k):
            a = [fmpz(0)] * 7
            for i, c in enumerate(B.coeffs()):
                a[i*k % 7] += c
            return fmpz_poly(a) % P

        R = (A * permute(A, -1)) % P
        R = (R * permute(R, 2) * permute(R, 4)) % P
        assert len(R) == 1
        return R[0]
    if d == 3:
        A %= fmpz_poly.cyclotomic(3)
        a, b = A[0], A[1]
        return a*a - a*b + b*b
    P = fmpz_poly.cyclotomic(d)
    return P.resultant(A % P)


def mod_norm(A, d, p):
    P = fmpz_poly.cyclotomic(d)
    g = nmod_poly([int(x % p) for x in P.coeffs()], p)
    a = nmod_poly([int(x % p) for x in A.coeffs()], p)
    return int(g.resultant(a))


def quadratic_cap(coeff):
    """Squarefree prime support for two or more vanishing cubic labels."""
    a, b, c = coeff
    if c == 0 and b == 0:
        return abs(a)
    g = (b*b - a*c - 21*c*c).gcd(a*b - 28*c*c)
    if g == 0:
        return abs(a*(a+21*c) - 28*b*c)
    a, b, c = a % g, b % g, c % g
    return g.gcd(a*(a+21*c) - 28*b*c)


def check_quadratic_cap():
    from itertools import product
    count = 0
    for p in (5, 11, 13, 17, 19):
        f = nmod_poly([-28, -21, 0, 1], p)
        assert f.gcd(f.derivative()).degree() == 0
        for triple in product(range(p), repeat=3):
            cut = quadratic_cap(tuple(fmpz(x) for x in triple))
            deg = f.gcd(nmod_poly(list(triple), p)).degree()
            assert (cut % p == 0) == (deg >= 2), (p, triple, cut, deg)
            count += 1
    note('finite quadratic-cap controls', count)


def run_minor_only(n):
    assert n >= 189 and n % 189 == 0
    D = lcm_upto(n)
    A = harmonic_fold(n, 189, D)
    coef, den = cubic_numerator_189(A)
    assert den == 18**3
    g = quadratic_cap(coef)
    note('quadratic internal cap bits', g.bit_length())
    g = strip(g, D)
    note('quadratic rough cap bits', g.bit_length(), str(g) if g.bit_length() < 256 else 'nontrivial')


def strip(x, D):
    x = abs(x)
    assert x != 0
    while True:
        g = x.gcd(D)
        if g == 1:
            return x
        x //= g


def run(n, extras=()):
    assert n >= 189 and n % 189 == 0
    D = lcm_upto(n)
    A = harmonic_fold(n, 189, D)
    note(n, 'harmonic vector built', D.bit_length())
    R, e2 = norm_189_integer(A, n)
    internal = strip(R.gcd(e2), D)
    note('internal rough cap bits', internal.bit_length())
    probes = (1000000007, 1000000009, 1000000033)
    for p in probes:
        assert R % p == mod_norm(fmpz_poly(A), 189, p)
    if n == 1750329:
        assert internal == 1
    proper = (3, 7, 9, 21, 27, 63)
    for d in (*proper, *extras):
        assert n % d == 0 and d != 189
        H = fold_from(A, d) if 189 % d == 0 else fmpz_poly(harmonic_fold(n, d, D))
        F = small_core_norm(H, d)
        for p in probes:
            assert F % p == mod_norm(H, d, p)
        if n <= 2000:
            direct = [D] + [D//j for j in range(1, n+1)]
            assert fmpz_poly(direct) % fmpz_poly([-1]+[0]*(d-1)+[1]) == H
            assert F == fmpz_poly.cyclotomic(d).resultant(H)
        g = R.gcd(F)
        r = strip(g, D)
        note('cap', d, 'norm bits', F.bit_length(), 'gcd bits', g.bit_length(),
             'rough bits', r.bit_length())
        assert r == 1, (n, d, 'nonempty rough support')
    if n <= 2000:
        assert R == fmpz_poly.cyclotomic(189).resultant(fmpz_poly(A))
    note('PASS', n, 'excluded conductors', (*proper, *extras))


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--target', action='store_true')
    cli.add_argument('--degree', type=int)
    cli.add_argument('--minors-only', action='store_true')
    cli.add_argument('--extras', type=int, nargs='*', default=())
    args = cli.parse_args()
    if args.minors_only:
        run_minor_only(args.degree or 1750329)
    elif args.target:
        run(1750329, args.extras)
    elif args.degree:
        run(args.degree, args.extras)
    else:
        check_quadratic_cap()
        run(189)
        run(1701)
        run(1323, (49, 147, 441))
        run_minor_only(189)
