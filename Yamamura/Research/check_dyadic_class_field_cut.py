#!/usr/bin/env python3
"""Exact replays for the Q3 dyadic class-field cut; no class-number oracle."""
from collections import Counter
from itertools import product
from math import gcd, lcm

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, isprime, primerange, primitive_root
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub

X = Symbol("X")
CERTIFICATES = {
    31: ((-1, -1, 0), 1),
    43: ((-4, -3, -3), 1),
    109: ((-1, -1, 0), 5),
    127: ((-3, -1, -2), 3),
    157: ((-15, -12, -11), 5),
    223: ((-3, -1, -2), 3),
    229: ((-3, -3, -2), 1),
}


def det(a):
    (b, c, d), (e, f, g), (h, i, j) = a
    return b * (f*j - g*i) - c * (e*j - g*h) + d * (e*i - f*h)


def cubic(q):
    assert isprime(q) and q % 6 == 1
    h = (q-1)//3
    g = int(primitive_root(q))
    cs = [set(a for a in range(1, q) if pow(a, h, q) == pow(g, h*i, q))
          for i in range(3)]
    assert 2 in cs[0] and 3 not in cs[0]
    label = {a:i for i, c in enumerate(cs) for a in c}
    tab = {}
    for i, j in product(range(3), repeat=2):
        coeff = Counter((a+b) % q for a in cs[i] for b in cs[j])
        assert all(len({coeff[a] for a in c}) == 1 for c in cs)
        # 1 = -(eta_0+eta_1+eta_2) in this basis.
        tab[i, j] = tuple(coeff[min(c)] - coeff[0] for c in cs)

    def mult(v):
        return [[sum(v[i]*tab[i, j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]

    def traces(v):
        mat = mult(v)
        return sum(mat[i][i] for i in range(3))

    assert det([[traces(tab[i,j]) for j in range(3)] for i in range(3)]) == q*q
    return label, cs, mult


def gamma_checks():
    for q, (v, exponent) in CERTIFICATES.items():
        _, _, mult = cubic(q)
        a = mult(v)
        assert exponent % 2 and abs(det(a)) == 2**exponent
        # det=0 mod 2 and a nonzero minor => exactly one dyadic component vanishes.
        assert any((a[i][j]*a[k][l]-a[i][l]*a[k][j]) % 2
                   for i in range(3) for k in range(i)
                   for j in range(3) for l in range(j))


def ring_mul(a, b, d):
    c = Counter()
    for i, x in a.items():
        for j, y in b.items():
            c[(i+j)%d] += x*y
    return {i:x%8 for i,x in c.items() if x%8}


def v_coeffs(n, d):
    k = n.bit_length()-1
    top = 1 << k
    assert 6*top <= 4*n < 7*top
    # L/2^k has square 1 modulo 8. Compute the true low digits of A/c;
    # only denominators divisible by 2^(k-2) can contribute.
    a = Counter()
    for j in range(top//4, n+1, top//4):
        t = j
        e = top
        while t % 2 == 0:
            t //= 2
            e //= 2
        a[j%d] += e*pow(t,-1,8)
    if n <= 1700:
        L = lcm(*range(1,n+1))
        b = Counter({0:L})
        for j in range(1,n+1):
            b[j%d] += L//j
        assert all((b[i]-(L//top)*a[i]) % 8 == 0 for i in set(b)|set(a))
    v = ring_mul(a, {(-i)%d:x for i,x in a.items()}, d)
    v[0] = (v.get(0,0)-1)%8
    assert all(t % 4 == 0 for t in v.values())
    z = top//4
    expected = Counter(t*z%d for t in [3,-3,4,-4])
    assert {i for i,t in v.items() if t == 4} == {i for i,t in expected.items() if t%2}
    return {i for i,t in v.items() if t == 4}


def phi2(d):
    rad = 1
    for p in factorint(d):
        rad *= int(p)
    return sum(1 << (e[0]*(d//rad)) for e,c in Poly(cyclotomic_poly(rad,X),X).terms()
               if int(c)%2)


def rem2(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def bit_trace(q, d, js, label):
    a = 0
    for u in range(1,(d+1)//2):
        if gcd(u,d)==1 and (d%q or label[u%q]==0):
            for e in js:
                a ^= 1 << ((u*e)%d)
    return a


def labels_formula(n, q, label):
    s = {0, label[3]}
    for r in factorint(n):
        if r not in (3, q):
            g = -label[int(r)%q]
            s ^= {(j+g)%3 for j in s}
    return s


def verify_trace(n, q):
    label, cs, _ = cubic(q)
    a = 0
    for d0 in divisors(n):
        d = int(d0)
        if d == 1:
            continue
        topdigit = v_coeffs(n,d)
        tr = bit_trace(q,d,topdigit,label)
        pol = phi2(d)
        if d%q:
            r = rem2(tr, pol)
            assert r in (0,1)
            a ^= r
            continue
        # Compare the independently enumerated Galois trace with the predicted
        # Gaussian periods, lifted as zeta_q=zeta_d^(d/q).
        m = d//q
        c = set()
        if m%q:
            for j in (1,3):
                # Ramanujan sum from the divisor formula, no floating point.
                from sympy import mobius
                rj = sum(int(t)*int(mobius(m//t)) for t in divisors(gcd(m,j)))
                if rj%2:
                    C = label[j*pow(m,-1,q)%q]
                    c ^= {C}
        predicted = 0
        for C in c:
            for u in cs[C]:
                predicted ^= 1 << (u*(d//q))
        assert rem2(tr ^ predicted, pol)==0, (n,q,d)
    assert a==0
    # Independent exact sum of conductor traces by direct Ramanujan counts.
    acc = set()
    from sympy import mobius
    for m in divisors(n//q):
        m = int(m)
        if m%q==0:
            continue
        for j in [1,3]:
            rj = sum(int(t)*int(mobius(m//t)) for t in divisors(gcd(m,j)))
            if rj%2:
                acc ^= {label[j*pow(m,-1,q)%q]}
    assert acc==labels_formula(n,q,label)
    return acc


def no_small_split_support(q):
    """Sufficient exact unramified support check for the prime-square control."""
    n = q*q
    label, _, _ = cubic(q)
    k = n.bit_length()-1
    assert 6*(1<<k) <= 4*n < 7*(1<<k)
    tested, excluded_conjugation, excluded_degree = 0,0,0
    for p0 in primerange(3, n+1):
        p = int(p0)
        if p==q or label[p%q] != 0:
            continue
        f = 1
        while pow(p,f,q)!=1:
            f += 1
        if f%2==0:
            excluded_conjugation += 1
            continue
        N = p
        while N*p<=n:
            N *= p
        m = n//N
        assert m <= q
        if m == 1:
            continue
        H = [pow(j,-1,p) for j in range(m,0,-1)]
        lower = gf_pow_mod([1,0],q,H,p,ZZ)
        assert gf_gcd(gf_sub(lower,[1],p,ZZ),H,p,ZZ)==[1]
        tested += 1
        if pow(p,f,q*q)!=1:
            assert m-1 < q*f
            excluded_degree += 1
            continue
        upper = gf_pow_mod([1,0],q*q,H,p,ZZ)
        assert gf_gcd(gf_sub(upper,[1],p,ZZ),H,p,ZZ)==[1]
        tested += 1
    return tested, excluded_conjugation, excluded_degree


def actual_pair():
    q,p,r=31,311,951427
    assert all(isprime(a) for a in (q,p,r))
    label,cs,_=cubic(q)
    n=(q*r)**2
    assert n==869910016212169
    k=n.bit_length()-1
    assert 6*(1<<k)<=4*n<7*(1<<k)
    assert all(pow(p,f,r)!=1 for f in range(1,299))
    N=p**5
    assert N<=n<N*p
    m,v=n//N,n//(N//p)
    assert (m,v)==(299,92989)
    H=[pow(i,-1,p) for i in range(m,0,-1)]
    lower=gf_gcd(gf_sub(gf_pow_mod([1,0],q,H,p,ZZ),[1],p,ZZ),H,p,ZZ)
    upper=gf_gcd(gf_sub(gf_pow_mod([1,0],q*q,H,p,ZZ),[1],p,ZZ),H,p,ZZ)
    w=260
    assert pow(w,q,p)==1 and w!=1
    indices=[5,14]
    a,b=[pow(w,i,p) for i in indices]
    assert lower==upper==[1,(-a-b)%p,a*b%p]
    # A second low digit at a simple Teichmueller root.
    mod=p*p
    roots=[pow(t,p,mod) for t in (a,b)]
    assert roots==[61904,39504]
    vals=[]
    for z in roots:
        assert pow(z,q,mod)==1 and pow(z,p,mod)==z
        # Scan the actual coefficients surviving modulo p^2, once in order
        # and once separated into the two p-adic bands.
        val=0
        y=1
        for j in range(1,v+1):
            y=y*z%mod
            assert j<p*p
            val+=(p*pow(j,-1,mod) if j%p else pow(j//p,-1,mod))*y
        check=(sum(pow(j,-1,mod)*pow(z,p*j,mod) for j in range(1,m+1))
               + p*sum(pow(j,-1,p)*pow(z,j,p) for j in range(1,v+1) if j%p))
        assert val%mod==check%mod
        vals.append(val%mod)
    assert vals==[7464,86458]
    assert all(x%p==0 and x!=0 for x in vals)
    # Relative cubic labels distinguish the two primes. Compute the
    # character of beta_0 directly on the Gaussian period residues.
    periods=[sum(pow(w,i,p) for i in C)%p for C in cs]
    gamma=[(-periods[i]-periods[(i+1)%3])%p for i in range(3)]
    labs=[label[i] for i in indices]
    assert labs==[2,1]
    assert [pow(gamma[i]*pow(gamma[(i+1)%3],-1,p)%p,(p-1)//2,p)
            for i in labs]==[1,p-1]
    eta=labels_formula(n,q,label)
    # eta vectors are a permutation of the standard basis in degree 3;
    # gamma_j=-eta_j-eta_(j+1) vanishes in the remaining slot.
    assert [int(i in eta) for i in (2,0,1)]==[1,0,1]


def synthetic_pair():
    # Exact square rational norm and a nonconstant dyadic vector can coexist.
    q=31
    _, _, mult=cubic(q)
    v=tuple(-45+4*(i==0) for i in range(3))  # alpha=45+4 eta_0 >0
    assert det(mult(v))==23*3319
    p=23
    def rotate(w):
        return (w[2],w[0],w[1])
    a=mult(v)
    rot=mult(rotate(v))
    B=[[sum(a[i][k]*rot[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    assert det(B)==(23*3319)**2
    assert any(B[i][j]%p for i,j in product(range(3), repeat=2))
    assert all((B[i][j]*B[k][l]-B[i][l]*B[k][j])%p==0
               for i in range(3) for k in range(i)
               for j in range(3) for l in range(j))
    # T mod 8 is 1+4(eta_0+eta_1) and the period vectors are independent.
    assert all((B[i][j] - (int(i==j)+4*mult((1,1,0))[i][j]))%8==0
               for i,j in product(range(3), repeat=2))


if __name__ == "__main__":
    gamma_checks()
    for n in (25,49,441,841,1681):
        for d in divisors(n):
            if d>1:
                v_coeffs(n,int(d))
    for q in (157,223,229):
        assert len(verify_trace(q*q,q))==2
        print(q, no_small_split_support(q), flush=True)
    assert len(verify_trace(465**2,31))==2
    synthetic_pair()
    actual_pair()
    print("dyadic mod-8, cubic Kummer inputs, and exact small split support: PASS")
