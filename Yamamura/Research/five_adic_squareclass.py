"""Check the exact 5-adic square-class formula (prose candidate)."""
import argparse
from fractions import Fraction
from math import isqrt


def vp(n):
    assert n
    n = abs(n)
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


def valunit(r):
    r = Fraction(r)
    a, b = vp(r.numerator), vp(r.denominator)
    return a-b, (r.numerator//5**a)*pow(r.denominator//5**b, -1, 5)%5


def harmonic_tree():
    h = Fraction(0)
    vals = {}
    for k in range(1, 125):
        h += Fraction(1, k)
        vals[k] = valunit(h)[0]
    frontier = [1,2,3,4]
    positive = {}
    while frontier:
        k = frontier.pop()
        if vals[k] > 0:
            positive[k] = vals[k]
            frontier.extend(range(5*k, 5*k+5))
    assert positive == {4:2,20:1,24:1}
    return positive


def local5(n):
    assert n >= 5 and n % 4 == 1
    a = vp(n)
    d = n//5**a
    q, e = 1, 0
    while 5*q <= n:
        q *= 5
        e += 1
    m = n//q
    t = 0
    # Only the m=4 and a>0 case needs the harmonic valuation.
    # Because d is odd and not divisible by 5, h_d has v5<=0;
    # repeated r=0 harmonic recurrence gives v5(h_n)=v5(h_d)-a.
    # Compute v5(h_d) by following its base-5 ancestors. If v<=0,
    # all children have v-1; the only positive ancestors are 4,20,24.
    if m == 4 and a:
        digits = []
        k = d
        while k:
            digits.append(k)
            k //= 5
        known = {1:0,2:0,3:0,4:2,20:1,21:0,22:0,23:0,24:1,
                 **{k:0 for k in range(100,105)},
                 **{k:0 for k in range(120,125)}}
        v = known[digits[-1]]
        for k in reversed(digits[:-1]):
            v = v-1 if v <= 0 else known[k]
        assert v <= 0
        t = e+v-a
        assert t >= 0
    r_val = (5**a-1)*t
    r_unit = 1 if m != 4 else d*(4 if d%3 == 0 else 1)%5
    v = a-e*(n-1)+r_val
    unit = d*r_unit%5
    witness = bool(v%2 or unit in (2,3))
    return v, unit, witness


def direct(n):
    import sympy as sp
    x = sp.Symbol('x')
    f = sp.Poly(1+sum(x**k/sp.Integer(k) for k in range(1,n+1)), x)
    return valunit(f.discriminant())


def determinant_mod(A, M):
    """Row elimination in Z/M, M a power of 5; select min-valuation pivot."""
    z = 1
    for i in range(len(A)):
        candidates = [(vp(A[j][i]),j) for j in range(i,len(A)) if A[j][i]]
        if not candidates:
            return 0
        v,j = min(candidates)
        if j != i:
            A[i],A[j] = A[j],A[i]
            z = -z
        pv = 5**v
        pivot = A[i][i]
        z = z*pivot % M
        if not z:
            return 0
        inv = pow(pivot//pv,-1,M//pv)
        for j in range(i+1,len(A)):
            c = A[j][i]//pv*inv % (M//pv)
            if c:
                A[j][i:] = [(a-c*b)%M for a,b in zip(A[j][i:],A[i][i:])]
    return z


def direct_mod(n, precision):
    """Independent geometric-quotient determinant of 5^e F_n, mod 5^precision."""
    M = 5**precision
    q,e = 1,0
    while 5*q <= n:
        q *= 5
        e += 1
    col = [0]*n
    col[0] = q % M
    for k in range(1,n+1):
        b = vp(k)
        col[k%n] = (col[k%n]+5**(e-b)*pow(k//5**b,-1,M))%M
    A = [[(col[(i-j)%n]-col[(n-1-j)%n])%M for j in range(n-1)]
         for i in range(n-1)]
    R = determinant_mod(A,M)
    assert R, (n,precision)
    a = vp(n)
    v = vp(R)
    return a-e*(n-1)+v, n//5**a*(R//5**v)%5


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', type=int, default=45)
    ap.add_argument('--mod-check', type=int, default=121)
    ap.add_argument('--limit', type=int, default=1000000)
    args = ap.parse_args()
    print('harmonic positive nodes', harmonic_tree())
    checks = 0
    for n in range(5,args.check+1,4):
        assert local5(n)[:2] == direct(n), (n,local5(n),direct(n))
        checks += 1
    mod_checks = 0
    for n in range(5,args.mod_check+1,4):
        assert local5(n)[:2] == direct_mod(n, 8), (n,local5(n))
        mod_checks += 1
    total = witnesses = squares = singular = 0
    for n in range(5,args.limit+1,4):
        v,u,w = local5(n)
        a = vp(n)
        assert v%2 == a%2
        assert not a%2 or w
        total += 1
        witnesses += w
        if isqrt(n)**2 == n:
            squares += 1
            assert not w
        q = 1
        while 5*q <= n: q *= 5
        singular += bool(a and n//q == 4)
    print(dict(exact_checks=checks, modular_determinants=mod_checks, degrees=total, witnesses=witnesses,
               square_degrees=squares, singular_cases=singular))


if __name__ == '__main__':
    main()
