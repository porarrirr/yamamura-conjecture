"""Exact finite-field controls for the square-exponent trace boundary.
Requires SymPy 1.14.0. No numerical roots, no probabilistic primality.
"""
from collections import Counter
from time import perf_counter
from sympy import Poly, symbols, resultant, primerange

x, t, u = symbols('x t u')


def leg(a, p):
    a = int(a) % p
    return 0 if not a else (1 if pow(a, (p-1)//2, p) == 1 else -1)


def geom(n, mod):
    """G_n(X) mod mod by binary concatenation (also for non-square n)."""
    p = mod.get_modulus()
    v = mod.gen
    one = Poly(1, v, modulus=p) % mod
    power, total = one, Poly(0, v, modulus=p)
    bpower, bsum = Poly(v, v, modulus=p) % mod, one
    while n:
        if n & 1:
            total = (total + power * bsum) % mod
            power = power * bpower % mod
        bsum = (bsum * (one + bpower)) % mod
        bpower = bpower * bpower % mod
        n >>= 1
    return total


def hpoly(p, m):
    return Poly(sum((m*pow(j, -1, p) % p)*x**(j-1)
                    for j in range(1, m+1)), x, modulus=p)


def trace_poly(h):
    p = h.get_modulus()
    # Res(h, X²-TX+1) = h(0) times the monic trace polynomial.
    return Poly(resultant(h.as_expr(), x*x-t*x+1, x), t, modulus=p).monic()


def dickson_and_center(s, mod):
    p = mod.get_modulus()
    # D_j(t) and K_s(t)=1+sum_{1<=j<=(s-1)/2} D_j(t).
    # For these small controls use the recurrence, not a root evaluation.
    zero = Poly(0, t, modulus=p)
    if mod.degree() == 0:
        return zero, zero
    a, b = Poly(2, t, modulus=p) % mod, Poly(t, t, modulus=p) % mod
    k = Poly(1, t, modulus=p) % mod
    for j in range(1, s+1):
        if j <= (s-1)//2:
            k = (k + b) % mod
        if j == s:
            return b, k
        a, b = b, (Poly(t, t, modulus=p)*b-a) % mod
    raise AssertionError


def center(s, mod):
    return dickson_and_center(s, mod)[1]


def pushforward(T, s):
    p = T.get_modulus()
    d, _ = dickson_and_center(s, T)
    return Poly(resultant(T.as_expr(), u-d.as_expr(), t).subs(u, t),
                t, modulus=p).monic()


def check(h, s, p):
    direct = int(h.resultant(geom(s*s, h))) % p
    T = trace_poly(h)
    U = pushforward(T, s)
    W = T*U
    K = center(s, W)
    tr = int(W.resultant(K)) % p
    c = int(h.TC()) * (-1)**h.degree() % p
    assert direct == pow(c, (s*s-1)//2, p)*tr % p
    fs = W.factor_list()[1]
    boundary = Poly(1, t, modulus=p)
    singular = False
    for f, a in fs:
        if K % f == 0:
            singular = True
        if a % 2:
            boundary *= f
    assert singular == (direct == 0)
    if not singular:
        res = 1 if boundary.degree() == 0 else int(boundary.resultant(K % boundary)) % p
        assert leg(res, p) == leg(direct, p)
    # G_s and G_s(X^s) have no common zero in char p when p does not divide s.
    if s % p:
        a = geom(s, h)
        # G_s(X^s) via modular composition
        power = Poly(x, x, modulus=p) % h
        z = Poly(1, x, modulus=p) % h
        for _ in range(s):
            z = z*power % h
        b = Poly(0, x, modulus=p)
        for _ in range(s):
            b = (b*z+1) % h
        assert h.gcd(a).gcd(b).degree() == 0
    return direct, boundary.degree(), singular, not h.gcd(h.diff()).degree() == 0


def main():
    start = perf_counter()
    counts = Counter()
    examples = {}
    for p in primerange(5, 32):
        for m in range(2, min(p, 8)):
            h = hpoly(p, m)
            for s in range(3, 42, 2):
                n = s*s
                q = 1
                while q*p <= n:
                    q *= p
                direct, bd, sing, rep = check(h, s, p)
                counts['checks'] += 1
                counts['singular'] += sing
                counts['repeated_h'] += rep
                if q >= p and n//q == m:
                    counts['admissible'] += 1
                    counts['admissible_ramified'] += s % p == 0
                    if not sing and bd < 2*(m-1):
                        counts['admissible_boundary_savings'] += 1
                    if not sing and bd == 0:
                        counts['admissible_empty_boundary'] += 1
                    if not sing and bd < 2*(m-1) and leg(direct,p)==-1:
                        counts['admissible_negative_with_savings'] += 1
                        examples.setdefault('negative_with_savings', (s,n,p,m,bd,direct))
                    if sing:
                        examples.setdefault('singular', (s,n,p,m,bd,direct))
                    if not sing and bd == 0:
                        examples.setdefault('empty_boundary', (s,n,p,m,bd,direct))
    # Synthetic repeated and collapsing power-map controls.
    for p in (5,7,11,13):
        for s in (3,5,7,9):
            h=Poly((x-1)**2*(x-2)*(x+2),x,modulus=p)
            check(h,s,p)
            counts['synthetic']+=1
    for s,p,expected in [(81,29,10),(83,29,12),(111,41,10),
                         (113,47,6),(115,41,10),(157,17,4)]:
        n=s*s; Q=1<<(n.bit_length()-1); q=p
        while q*p<=n: q*=p
        m=n//q
        assert 6*(Q//4)<=n<7*(Q//4)
        a,bd,sing,_=check(hpoly(p,m),s,p)
        assert not sing and bd==expected and leg(a,p)==-1
        counts['hard_quarter_negative_with_savings']+=1
    # Even multiplicity can conceal a genuine singular trace factor.
    p,s,m=11,25,5
    h=hpoly(p,m); T=trace_poly(h); U=pushforward(T,s); W=T*U
    K=center(s,W)
    assert W.gcd(K).degree()==1 and all(a%2==0 for _,a in W.factor_list()[1])
    assert h.resultant(geom(s*s,h))==0
    counts['even_multiplicity_singular_control']+=1
    p,s,m=37,111,9
    h=hpoly(p,m); T=trace_poly(h); U=pushforward(T,s); W=T*U
    K=center(s,W); B=Poly(1,t,modulus=p)
    for f,a in W.factor_list()[1]:
        if a%2: B*=f
    assert W.gcd(K).degree()==4 and B.gcd(K).degree()==0
    assert int(B.resultant(K%B))%p==23 and leg(23,p)==-1
    assert h.resultant(geom(s*s,h))==0
    assert s*s==12321 and 6*2048<=s*s<7*2048 and s*s//(p*p)==m
    counts['hard_quarter_singular_negative_boundary']+=1
    print(dict(counts))
    print(examples)
    print(f'PASS {perf_counter()-start:.2f}s')


if __name__ == '__main__':
    main()
