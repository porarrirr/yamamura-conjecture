"""Exact finite-field checks for Frobenius-periodic shifted square degrees.
Requires SymPy; no floating-point arithmetic used.
"""
from math import lcm
from sympy import Poly, Rational, Symbol, resultant, primerange, legendre_symbol, factorint

X = Symbol('x')

def H(m):
    return sum(X**j * Rational(1, j) for j in range(1, m+1))

def geom(n, f, p):
    # Binary concatenation: (x^a,S_a) * (x^b,S_b) = (x^(a+b), S_a+x^a S_b).
    one = Poly(1, X, modulus=p)
    power, total = one, Poly(0, X, modulus=p)
    x, s = Poly(X, X, modulus=p), one
    while n:
        if n & 1:
            total = (total + power*s).rem(f)
            power = (power*x).rem(f)
        n >>= 1
        if n:
            s = (s+x*s).rem(f)
            x = (x*x).rem(f)
    return total

def compressed(n, m, p):
    f = Poly.from_list([pow(j, -1, p) for j in range(m,0,-1)]+[0], X, modulus=p)
    g = geom(n, f, p)
    if g.is_zero:
        return 0
    # For odd n, Res(G_n,H) = Res(H,G_n).
    return int(f.resultant(g))*pow(int(f.LC()), n-1-g.degree(), p)%p

def direct(n, p):
    q = 1
    while q*p <= n:
        q *= p
    assert q > 1
    # Actual p-adically normalized F_n, not the compressed H_m.
    coeff = [0]*(n+1)
    for j in range(1,n+1):
        u, v = j, 1
        while u % p == 0:
            u //= p
            v *= p
        coeff[n-j] = (q//v)*pow(u,-1,p)%p
    coeff[n] = q%p
    f = Poly.from_list(coeff, X, modulus=p)
    g = Poly.from_list([1]*n, X, modulus=p)
    return int(g.resultant(f))%p

def main():
    r = resultant(sum(X**j for j in range(9)), H(4), X)
    assert r == Rational(203832571, 429981696)
    assert factorint(int(r.p)) == {73:1, 103:1, 27109:1}
    count = witnesses = 0
    for p in primerange(7, 100):
        for b in (1,3,5):
            n0 = (2+b)**2
            base = compressed(n0, 4, p)
            for e in (6,12,18):
                t = p**e
                n = (2*t+b)**2
                assert n//t**2 == 4 and t**2 <= n < p*t**2
                actual = compressed(n, 4, p)
                expected = base * pow(pow(4,-1,p), n-n0, p)%p
                assert actual == expected, (p,b,e,actual,expected)
                if actual:
                    assert legendre_symbol(actual,p) == legendre_symbol(base,p)
                if b == 1 and legendre_symbol(203832571,p) == -1:
                    assert legendre_symbol(actual,p) == -1
                    witnesses += 1
                count += 1
    direct_count = 0
    for p in (7,11):
        n = (2*p+1)**2
        assert direct(n,p) == compressed(n,4,p), (n,p)
        direct_count += 1
    # General degree-m theorem, m=9, opposite parity k=3,b=2.
    p,k,b = 11,3,2
    m = k*k
    e = lcm(*range(1,m))
    t = p**e
    n,n0 = (k*t+b)**2,(k+b)**2
    assert n//t**2 == m and t**2<=n<p*t**2
    assert sum(pow(j,-1,p) for j in range(1,m+1))%p != 0
    assert compressed(n,m,p) == compressed(n0,m,p)*pow(pow(m,-1,p),n-n0,p)%p
    print('constant',r,'factorization',factorint(int(r.p)))
    print('periodic equalities:',count,'nonsquare b=1 cases:',witnesses)
    print('direct full-degree resultant comparisons:',direct_count,'general m=9 check: 1')

if __name__ == '__main__':
    main()
