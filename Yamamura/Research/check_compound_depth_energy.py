#!/usr/bin/env python3
"""Exact controls for reciprocal-resultant all-depth compound energy."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

from sympy import Matrix, Poly, Rational, Symbol, integer_nthroot, isprime, primerange

X = Symbol("x")


def vp(value, p, cap):
    for e in range(cap):
        if value % p:
            return e
        value //= p
    return cap


def mul_mod(a, b, monic, q):
    n = len(monic)
    out = [0] * (2*n-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    for i in range(2*n-2, n-1, -1):
        u = out[i] % q
        if u:
            for j, v in enumerate(monic):
                out[i-n+j] -= u*v
    return [z % q for z in out[:n]]


def from_power_sums(traces, q):
    desc = [1]
    for i in range(1, len(traces)):
        desc.append(-sum(desc[i-j]*traces[j] for j in range(1, i+1))
                    * pow(i, -1, q) % q)
    return desc[::-1]


def function_polynomial(monic, q, h):
    """Charpoly of multiplication by h, using Newton traces in the quotient."""
    n = len(monic)
    s = [n]
    for i in range(1, n):
        s.append(-(i*monic[n-i] + sum(monic[n-j]*s[i-j] for j in range(1, i))) % q)
    a = [1] + [0]*(n-1)
    t = [n]
    for _ in range(n):
        a = mul_mod(a, h, monic, q)
        t.append(sum(x*y for x,y in zip(a,s)) % q)
    return from_power_sums(t, q)


def power_polynomial(monic, q):
    return function_polynomial(monic,q,[(-x) % q for x in monic])


def resultant(a, b):
    return int(Poly.from_list(a[::-1], X).resultant(Poly.from_list(b[::-1], X)))


def reciprocal_valuation(T, p, cap):
    q = p**cap
    cross = resultant(T, T[::-1]) % q
    diagonal = resultant(T, [1, 0, -1]) % q
    e_cross, e_diag = vp(cross, p, cap), vp(diagonal, p, cap)
    assert e_cross < cap and e_diag < cap
    assert e_cross >= e_diag and (e_cross-e_diag) % 2 == 0
    return (e_cross-e_diag)//2


def inv_power_mod(r, p, cap):
    return pow(r, p**(cap-1), p**cap)


def poly_eval(a, x, q):
    v = 0
    for c in a[::-1]:
        v = (v*x+c) % q
    return v


def split_roots(n, p):
    f = [1] + [pow(k, -1, p) for k in range(1,n+1)]
    return [r for r in range(2,p) if pow(r,n,p) == 1 and poly_eval(f,r,p) == 0]


def lift_quad(P, r, p, cap):
    """Generic direct factor Hensel replay, not based on the derivative identity."""
    q = p**cap
    # Expand P(y+r) by Horner.
    S = [P[-1]]
    for c in P[-2::-1]:
        S = [(r*S[0]+c) % q] + [(r*S[i]+S[i-1]) % q for i in range(1,len(S))] + [S[-1]]
    assert S[0] % p == S[1] % p == 0 and S[2] % p
    b = c = 0
    mod = p
    for _ in range(1, cap):
        work = S.copy()
        H = [0] * (len(S)-2)
        for j in range(len(S)-1,1,-1):
            H[j-2] = z = work[j]
            work[j-1] = (work[j-1]-b*z) % q
            work[j-2] = (work[j-2]-c*z) % q
        assert work[0] % mod == work[1] % mod == 0
        inv = pow(H[0],-1,p)
        h0 = work[0]//mod * inv % p
        h1 = (work[1]//mod - h0*H[1])*inv % p
        c += mod*h0
        b += mod*h1
        mod *= p
    z = inv_power_mod(r,p,cap)
    delta = (z-r) % q
    B = (2*delta+b)*pow(z,-1,q) % q
    C = (delta*delta+b*delta+c)*pow(z,-2,q) % q
    return z, B, C


def pair_delta(b,c,B,C):
    K = 1-B+C
    d0 = C-K*c
    d1 = -B+2*C-K*b
    return d0*d0-b*d0*d1+c*d1*d1


def local_profiles(n,p,cap,expected=None):
    q=p**cap
    P=[n]+[n*pow(k,-1,q) % q for k in range(1,n+1)]
    roots=split_roots(n,p)
    if expected is not None:
        assert roots == expected
    v=[]
    for r in roots:
        z,b,c=lift_quad(P,r,p,cap)
        assert pow(z,n,q)==1
        a=vp(poly_eval(P,z,q),p,cap)
        assert 0<a<cap and vp(c,p,cap)==a and vp(b,p,cap)>=a
        E=vp(c-b,p,cap)
        assert E>=a and (E>a)==((n*r-n-2)%p==0)
        v.append((z,b,c,a,E))
    cross=[]
    for (_,b,c,a,_),(_,B,C,A,_) in combinations(v,2):
        val=vp(pair_delta(b,c,B,C),p,cap)
        m=min(a,A)
        assert val>=2*m and ((val>2*m)==((C-c) % p**(m+1)==0))
        w=resultant([c,b,1],[C,-B+2*C,1-B+C]) % q
        assert w==pair_delta(b,c,B,C) % q
        cross.append((2*m,val))
    return (P, roots, [a for (_,_,_,a,_) in v], [E for (_,_,_,_,E) in v], cross)


def exact_global(n,p,cap,expected):
    P,roots,depths,self_v,cross=local_profiles(n,p,cap,expected)
    q=p**cap
    T=power_polynomial(P[:-1],q)
    e=reciprocal_valuation(T,p,cap)
    # Exact depth contribution from all known local quadratic blocks.
    bound=sum(self_v)+sum(v for _,v in cross)
    assert bound<=e
    # Compare raw norm depth with the actual harmonic critical resultant.
    ord_raw=vp(resultant(P,[1]*n),p,cap)
    assert ord_raw>=sum(depths)
    if (p-1) % n == 0:
        assert ord_raw == sum(depths)
    return (n,p,roots,depths,ord_raw,bound,e)


def above(x,n):
    A, den = Rational(x).as_numer_denom()
    A, den = abs(int(A)), abs(int(den))
    if not A:
        return 0
    for p in primerange(2, n+1):
        while A % p == 0:
            A //= p
        while den % p == 0:
            den //= p
    assert den == 1
    return A


def saturate(value,deleted_support):
    while (d := gcd(value,deleted_support)) > 1:
        value //= d
    return value


def gcd_basis(values):
    """An exact pairwise-coprime basis, not necessarily prime."""
    count = len(values)
    cols = {}
    for i,v in enumerate(values):
        if v>1:
            cols.setdefault(v,[0]*count)[i] += 1

    def add(x, exps):
        if x == 1:
            return
        dst = cols.setdefault(x,[0]*count)
        for i,a in enumerate(exps):
            dst[i] += a

    while True:
        match = next(((x,y,z) for x,y in combinations(cols,2) if (z:=gcd(x,y))>1),None)
        if match is None:
            break
        x,y,g = match
        a,b = cols.pop(x),cols.pop(y)
        add(x//g,a)
        add(y//g,b)
        add(g,[u+v for u,v in zip(a,b)])
    for i,v in enumerate(values):
        if v:
            assert prod(b**es[i] for b,es in cols.items()) == v
    return cols


def doubled_depths(vals):
    """Twice each distinct positive depth slope, keeping half its multiplicity."""
    hull=[]
    for x,y in enumerate(vals):
        if y is None:
            continue
        while len(hull)>1:
            (a,u),(b,v) = hull[-2:]
            if (v-u)*(x-b) < (y-v)*(b-a):
                break
            hull.pop()
        hull.append((x,y))
    for (a,u),(b,v) in zip(hull,hull[1:]):
        assert u>=v
        if u>v:
            assert (b-a)%2==0
            yield from [Fraction(2*(u-v),b-a)]*((b-a)//2)


def exact_factors(coefficients,n):
    values=[above(c,n) for c in coefficients]
    out=[]
    for b,es in gcd_basis(values).items():
        for j,e in enumerate(doubled_depths([v if a else None for a,v in zip(values,es)])):
            root,exact=integer_nthroot(b,e.denominator)
            assert exact
            if j==len(out):
                out.append(1)
            out[j] *= int(root)**e.numerator
    assert all(u%v==0 for u,v in zip(out,out[1:]))
    return out, gcd(*values[:4])


def exact_private_sector(n):
    # Independent rational characteristic polynomial, rather than modular traces.
    P = Poly(n + sum(Rational(n,k)*X**k for k in range(1,n+1)), X)
    C = Matrix(n,n,lambda i,j: int(i == j+1) if j != n-1 else -P.nth(i))
    I = Matrix.eye(n)
    Cn = C**n
    A = (Cn-I)*(C-I).inv()
    Q = Poly(A.charpoly(X).as_expr(), X)
    r = above(P.resultant(Poly(sum(X**k for k in range(n)),X)),n)
    factors, exact_K = exact_factors(Q.all_coeffs()[::-1],n)
    assert prod(factors)==r
    H = prod(f**(2*i+1) for i,f in enumerate(factors))
    alt = prod(factors[::2])//prod(factors[1::2])
    assert r%alt==0 and isqrt(r//alt)**2==r//alt
    V = saturate(r,exact_K)
    assert V == saturate(r,H//r)
    if n<=25:
        T = Poly(Cn.charpoly(X).as_expr(), X)
        rev = Poly.from_list(T.all_coeffs()[::-1], X)
        E2sq = above(T.resultant(rev) / T.resultant(Poly(1-X**2,X)),n)
        assert E2sq % (H*H) == 0
        Bsq = E2sq // (r*r)
        assert isqrt(Bsq)**2 == Bsq
        W = saturate(r,Bsq)
        assert V % W == 0
    else:
        W = None
    return r,H,alt,V,W,factors


def check_modular_newton(n,p,cap,expected_roots):
    P,roots,depths,self_v,cross=local_profiles(n,p,cap,expected_roots)
    mod=p**cap
    Q=function_polynomial(P[:-1],mod,[1]*n)
    e=[vp(x,p,cap) for x in Q]
    assert e[0]==sum(depths)<cap
    slopes=list(doubled_depths(e))
    assert all(s.denominator==1 for s in slopes)
    assert sorted(slopes)==sorted(depths)
    assert (gcd(p,*Q[:4])==p)==(len(depths)>1)
    return depths


def exact_content_controls():
    # Explicit symbolic resultant identity over QQ[t] with nontrivial
    # p-adic depths (integer beta here); checks multiplicativity/content.
    Y = Symbol("y")
    count = 0
    for roots in ((1,7,7,49),(13,13,169,5,13**3),(2,2,2,8,16,42)):
        Q = Poly(prod(X-b for b in roots),X,domain="QQ[y]")
        rev = Poly(prod(X+Y*b for b in roots),X,domain="QQ[y]")
        S = Poly(Q.resultant(rev),Y)
        K = abs(int(S.content()))
        for p in (2,3,7,13):
            expect=sum(min(vp(x,p,30),vp(y,p,30)) for x in roots for y in roots)
            assert vp(K,p,120)==expect
            count += 1
    return count

def synthetic_exact_depth_factors():
    count=0
    for p,q in ((11,13),(17,31),(37,43)):
        for a in range(1,5):
            for b in range(1,5):
                for c,d in ((1,4),(2,2),(0,3),(0,0),(6,1)):
                    P=Poly((X-1)*(X**2-p**a*q**b)*(X**2-p**c*q**d), X)
                    factors,K=exact_factors(P.all_coeffs()[::-1],5)
                    want=[p**max(a,c)*q**max(b,d),p**min(a,c)*q**min(b,d)]
                    assert factors==[x for x in want if x>1]
                    assert (K%p==0)==(c>0) and (K%q==0)==(d>0)
                    count+=1
    return count


def synthetic():
    count=0
    for p in (5,7,11,13,17):
        q=p**50
        for a in range(1,6):
            for A in range(1,6):
                for c0,C0 in ((1,1),(1,2),(3,1),(2,2),(p-1,1)):
                    b=p**a*(c0+C0)
                    B=p**A*(1+C0)
                    c=p**a*c0
                    C=p**A*C0
                    val=vp(pair_delta(b,c,B,C),p,50)
                    m=min(a,A)
                    assert val>=2*m and (val>2*m)==((C-c) % p**(m+1)==0)
                    assert resultant([c,b,1],[C,-B+2*C,1-B+C])%q==pair_delta(b,c,B,C)%q
                    count+=1
        # Independent product from explicit integer roots (possibly repeated),
        # versus Newton traces plus the diagonal-compound exact division.
        for roots in ((2,3,7),(3,3,3),(2,2,4,6),(12,18,45,8)):
            n=len(roots)
            P=[int(t) for t in Poly(prod(X-r for r in roots),X).all_coeffs()[::-1]]
            T=power_polynomial(P[:-1],q)
            expected=[int(t)%q for t in Poly(prod(X-r**n for r in roots),X).all_coeffs()[::-1]]
            assert T==expected
            direct=prod(1-(x*y)**n for x,y in combinations(roots,2))
            assert direct and reciprocal_valuation(T,p,50)==vp(direct,p,50)
            count+=1
    return count


if __name__=="__main__":
    print("synthetic checks:", synthetic())
    print("synthetic exact depth factors:", synthetic_exact_depth_factors())
    for n,p,rs in ((9,11,[]),(9,13,[]),(25,31,[2,4]),(25,751,[80]),(49,197,[]),(61,733,[183,607])):
        assert isprime(p)
        print("exact n,p,roots,depths,raw exponent,quadratic-block bound,compound exponent:",
              exact_global(n,p,38,rs))
    P,roots,depths,self_v,cross=local_profiles(1089,2179,5,[1446,2015])
    assert (2179-1) % 1089 == 0
    print("full-split local n=1089,p=2179",roots,depths,self_v,cross)

    # Known #433 nonsplit f=2 control. The full root degree, not the
    # number of linear roots, controls both the Newton and compound data.
    n,p,cap=21,41,16
    modulus=p**cap
    P=[n]+[n*pow(k,-1,modulus)%modulus for k in range(1,n+1)]
    gg=Poly.from_list(P[::-1],X,modulus=p).gcd(Poly.from_list([1]*n,X,modulus=p))
    assert gg.degree()==2 and gg.is_irreducible
    Q=function_polynomial(P[:-1],modulus,[1]*n)
    assert list(doubled_depths([vp(x,p,cap) for x in Q]))==[1,1]
    assert exact_global(n,p,cap,[])[-3:]==(2,0,4)
    print("nonsplit n=21,p=41 geometric depth list: [1, 1]")
    # Hard n=25, exact global algorithm without factoring its integer norms.
    _,r_ex,d_ex,s_ex,_=local_profiles(165,353,7,[185])
    assert d_ex==[1] and s_ex==[2]
    print("actual distinguished self-pair n=165,p=353",r_ex,d_ex,s_ex)
    print("Gauss content controls:", exact_content_controls())
    for n,p,rs in ((25,31,[2,4]),(25,751,[80]),(49,197,[]),(61,733,[183,607])):
        print("modular Newton depths",n,p,check_modular_newton(n,p,18,rs))
    for n in (9,25,49):
        r,H,alt,V,W,factors=exact_private_sector(n)
        if n==25:
            assert r % 31**2 == 0 and H % 31**4 == 0 and W % 31 and V % 31
            assert W % 751 == 0 and W % 751**2 and isqrt(W)**2 != W
            assert V % 751 == 0 and V % 751**2 and isqrt(V)**2 != V
        print("exact gcd-basis/Newton n, raw/energy/alternating/isolated bits, depth factors:",
              n,r.bit_length(),H.bit_length(),alt.bit_length(),V.bit_length(),
              [x.bit_length() for x in factors])
