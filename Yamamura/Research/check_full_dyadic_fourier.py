#!/usr/bin/env python3
"""Exact cyclotomic Fourier and diagonal cubic controls (Python 3.12 + SymPy)."""

from functools import cache
from itertools import combinations
from math import gcd, lcm

from sympy import Poly, cyclotomic_poly, discriminant, divisors, factorint, isprime, primitive_root, symbols


@cache
def units(n):
    return tuple(a for a in range(n) if gcd(a, n) == 1)


def oddpart(n):
    return n // (n & -n)


def powers(a, n):
    v = 1 % n
    vals = []
    while not vals or v != vals[0]:
        vals.append(v)
        v = v * a % n
    return vals


def killed_group(n):
    # Galois group over the maximal odd-degree subfield with split 2.
    ps = [int(p)**int(e) for p, e in factorint(n).items()]
    out = {1}
    for m in ps:
        g = int(primitive_root(m))
        a = pow(g, oddpart(len(units(m))), m)
        lift = (1 + (a - 1)*(n//m)*pow(n//m, -1, m)) % n
        out = {b*u % n for b in out for u in powers(lift, n)}
    return {b*u % n for b in out for u in powers(2, n)}


def cyclic_labels(n, H):
    m = len(units(n)) // len(H)
    for g in units(n):
        labels = [pow(g, j, n) for j in range(m)]
        index = {v*h % n: j for j, v in enumerate(labels) for h in H}
        if len(index) == len(units(n)):
            return labels, index
    raise AssertionError("checker controls are required to have cyclic quotient")


def poly_div(f, g):
    q = 0
    while f.bit_length() >= g.bit_length():
        d = f.bit_length() - g.bit_length()
        q ^= 1 << d
        f ^= g << d
    return q, f


@cache
def cyclo(n):
    r = (1 << n) | 1
    for d in divisors(n)[:-1]:
        r, residue = poly_div(r, cyclo(d))
        assert residue == 0
    return r


def shift(f, i, n):
    i %= n
    return ((f << i) & ((1 << n) - 1)) ^ (f >> (n - i))


def poly_with_exponents(exponents, n):
    # Sparse parity accumulation avoids quadratic-cost integer xor while building.
    out = bytearray((n + 7) // 8)
    for e in exponents:
        e %= n
        out[e // 8] ^= 1 << (e % 8)
    return int.from_bytes(out, "little")


def squared(f, n):
    raw = f.to_bytes((n + 7)//8, "little")
    return poly_with_exponents(
        (2*i+j*2 for i in range(0, n, 8) for j in range(8) if raw[i//8] >> j & 1), n)


def harmonic_digit(n):
    M = 1 << (n.bit_length() - 1)
    assert M >= 8 and 6*M <= 4*n < 7*M
    nonzero = {}
    for j in range(1, n+1):
        low = j & -j
        c = (M//low) * pow(j//low, -1, 8) % 8
        if c:
            nonzero[j] = c
    assert [i//(M//4) for i in nonzero] == [1, 2, 3, 4, 5, 6]
    seq = list(nonzero.values())
    assert seq == [4, 2, 4, 1, 4, 6]
    auto = [sum(a*b for a,b in zip(seq, seq[j:]))%8 for j in range(6)]
    assert auto == [1, 0, 0, 4, 4, 0]
    return M


def quotient_character(n, ds, index, k, m):
    for d in ds:
        by_residue = {}
        for g, i in index.items():
            r, a = g%d, k*i%m
            b = by_residue.setdefault(r, a)
            if a != b:
                break
        else:
            return d, by_residue
    raise AssertionError("conductor missing")


def test(n, nonzero_makers):
    M = harmonic_digit(n)
    assert gcd(M, n) == 1
    ds = divisors(n)
    H = killed_group(n)
    labels, index = cyclic_labels(n, H)
    m, N = len(labels), lcm(n, len(labels))
    F = cyclo(N)
    red = lambda u: poly_div(u, F)[1]
    hds = [(d, {u%d for u in H}) for d in ds if d>1]

    # All actual conductor words enter, including d not carrying the character.
    # Powers M/4 act trivially on these labels since 2 belongs to H.
    def word(g, a, b):
        return poly_with_exponents(
            (N//d*c*g*h for d,S in hds for h in S for c in (a,b)), N)

    ts = [word(g, 1, 3) for g in labels]
    for g, t in zip(labels, ts):
        assert red(t ^ word(g, 3*(M//4), M)) == 0
        assert red(t ^ squared(t, N)) == 0
    pars = 0
    for t in ts:
        pars ^= t
    assert red(pars) == 0

    primes = sorted(factorint(n))
    nonzero = []
    for k in range(m):
        f, table = quotient_character(n, ds, index, k, m)
        tau = poly_with_exponents((N//f*u + N//m*table[u] for u in units(f)), N)
        assert red(tau) != 0
        found = 0
        for j, t in enumerate(ts):
            found ^= shift(t, (N//m)*k*j, N)
        pv = tau
        if f%3:
            pv ^= shift(pv, -(N//m)*table[3%f], N)
            outside = [p for p in primes if p != 3 and f%p]
        else:
            if (n//f)%3 == 0:
                pv = 0
            outside = [p for p in primes if f%p]
        for p in outside:
            pv ^= shift(pv, N//m*table[p%f], N)
        assert red(found ^ pv) == 0
        if red(found):
            nonzero.append((k, f))
    assert nonzero == nonzero_makers
    print("actual conductor Fourier", n, "quotient", m, "nonzero (mode, conductor)", nonzero, flush=True)


def oriented_repair(n):
    M = harmonic_digit(n)
    H = killed_group(n)
    reps, ix = cyclic_labels(n, H)
    assert len(reps)==3
    F = cyclo(n)
    red = lambda a: poly_div(a, F)[1]
    ds = [d for d in divisors(n) if d%7==0]
    S = {d: set(powers(2,d)) for d in ds}
    # Direct modulo-4 expression from the harmonic six-term vector:
    # divide by its odd-root leading monomial, trace the coefficients of 2.
    v = [poly_with_exponents(
        (n//d*g*h*(M//4)*j for d in ds for h in S[d] for j in (-2,2)), n)
         for g in reps]
    w = [poly_with_exponents(
        (n//d*g*h for d in ds for h in (S[d]|{-u%d for u in S[d]})), n)
         for g in reps]
    assert all(not red(a^b) for a,b in zip(v,w))
    assert all(red(a ^ squared(a,n))==0 for a in v)
    # q=63 additive and order-3 multiplicative frequencies are in the same ring.
    f, tab = quotient_character(n, divisors(n), ix, 1, 3)
    assert f==63
    tau = poly_with_exponents((n//f*a+n//3*tab[a] for a in units(f)), n)
    found=0
    for j,u in enumerate(v):
        found ^= shift(u,n//3*j,n)
    assert red(found)==red(tau)!=0
    print("oriented mod-4 repair",n,"faithful conductor",f,flush=True)


def diagonal_field():
    n = 63
    H = killed_group(n)
    assert sorted(H) == [1,2,4,8,16,31,32,47,55,59,61,62]
    # Odd-order subgroup among the split residues.
    assert sorted(h for h in H if pow(h, 3, n) == 1) == [1,4,16]
    labels, _ = cyclic_labels(n, H)
    x = symbols("x")
    F = Poly(cyclotomic_poly(n, x), x)
    eta = [Poly(sum(x**(g*h%n) for h in H),x)%F for g in labels]
    assert sum(eta, Poly(0,x)) % F == Poly(0,x)
    pair = sum(((a*b)%F for a,b in combinations(eta,2)),Poly(0,x)) % F
    trip = (eta[0]*eta[1]*eta[2]) % F
    assert pair == Poly(-21,x) and trip == Poly(28,x)
    gamma = [a+Poly(1,x) for a in eta]
    assert (gamma[0]*gamma[1]*gamma[2]) % F == Poly(8,x)
    assert discriminant(x**3-21*x-28,x)==4*63**2
    Q=x**4-12*x**2-64*x+324
    assert discriminant(Q,x)==2**20*63**2
    print("conductor-63 periods", labels, "norm(gamma)=8; A4 discriminant", discriminant(Q,x))


def genuine_below_degree_control():
    p, n, e = 883, 9*49**92, 53
    x = symbols("x")
    assert isprime(p) and p%63 == 1
    Q = Poly(x**4-12*x**2-64*x+324, x, modulus=p)
    qa = Poly(x**2+208*x-313, x, modulus=p)
    qb = Poly(x**2-208*x+298, x, modulus=p)
    assert Q == qa*qb
    assert [(int(discriminant(q))%p) for q in (qa,qb)] == [366,571]
    assert [pow(d,(p-1)//2,p) for d in (366,571)] == [p-1,p-1]
    assert pow(-2,441,p) == 1
    assert all(pow(-2,441//q,p) != 1 for q in (3,7))
    M = 1 << (n.bit_length()-1)
    assert 6*M < 4*n < 7*M
    assert 2*p**e < n < 3*p**e and n%441 == 0
    top = n//p**(e-1)
    assert top == 2*p+63
    z = pow(-2,p,p*p)
    assert z == 244589 and pow(z,441,p*p) == 1
    # Do not use q_3 or the derived second-digit formula here.
    v = sum((p if k%p else 1)*pow(z,k,p*p)*pow(k if k%p else k//p,-1,p*p)
            for k in range(1,top+1)) % (p*p)
    assert v == 414127 == p*469
    print("below-degree control", p, "binary exponent", n.bit_length()-1,
          "prime exponent", e, "first normalized digit", v//p, flush=True)


def oriented_probe():
    """Unramified dyadic multiplication and exact norm-probe certificate."""
    modulus = 64
    one = (1,0,0,0,0,0)
    zero = (0,0,0,0,0,0)
    def add(a,b): return tuple((x+y)%modulus for x,y in zip(a,b))
    def scale(k,a): return tuple(k*x%modulus for x in a)
    def mul(a,b):
        cs=[0]*11
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                cs[i+j]=(cs[i+j]+x*y)%modulus
        # X^6+X+1 is irreducible modulo 2.
        for i in range(10,5,-1):
            cs[i-6]=(cs[i-6]-cs[i])%modulus
            cs[i-5]=(cs[i-5]-cs[i])%modulus
        return tuple(cs[:6])
    def rpow(a,b):
        v=one
        while b:
            if b%2:v=mul(v,a)
            a=mul(a,a);b//=2
        return v
    def sm(terms):
        acc=zero
        for v in terms:acc=add(acc,v)
        return acc
    def scalar(a,m=8):
        assert all(t%m==0 for t in a[1:])
        return a[0]%m
    x=symbols("x")
    assert Poly(x**6+x+1,x,modulus=2).is_irreducible
    z=rpow((0,1,0,0,0,0),2**36)
    assert rpow(z,63)==one and all(rpow(z,k)!=one for k in (21,9))
    zp=[rpow(z,k) for k in range(63)]
    H=powers(2,63);HR=killed_group(63)
    g0=[1,5,25]; gs=g0+[-k for k in g0]
    word=[]
    for g in gs:
        B=one
        for d in (7,21,63):
            for h in powers(2,d):
                value=sm(scale(c,zp[g*h*j*(63//d)%63])
                         for j,c in enumerate((4,2,4,1,4,6),1))
                B=mul(B,value)
        B=scale(5,B)
        correction=add(one,scale(4,sm(zp[-g*h%63] for h in H)))
        word.append((scalar(B),scalar(mul(B,correction))))
    assert [r[0] for r in word]==[3,1,7,7,1,3]
    silent=[r[1] for r in word]
    assert silent==[7,5,7,7,5,7]
    eta=[scalar(sm(zp[g*h%63] for h in HR),64) for g in g0]
    assert eta==[9,20,35]
    f=Poly(x**3-21*x-28,x)
    A=Poly(43+41*x+8*x*x,x); B=Poly(9+9*x+2*x*x,x)
    b=Poly(435+411*x+80*x*x,x)
    assert A*A+7*B*B-64*b==Poly(908+92*x,x)*f
    assert b==Poly(1+x,x)*Poly(3+2*x,x)*Poly(5+5*x+x*x,x)%f
    assert f.resultant(b)==8
    data=[]
    for v in eta:
        a=int(b.eval(v))%64
        v=(a&-a).bit_length()-1
        data.append((v,(a>>v)%8))
    assert data==[(1,3),(0,7),(2,5)]
    def hilbert_bit(u, row):
        v,w=row
        return (((u*u-1)//8)*v+((u-1)//2)*((w-1)//2))%2
    bits=[sum(hilbert_bit(u,data[(j+k)%3]) for j,u in enumerate(silent[:3]))%2
          for k in range(3)]
    assert bits==[1,0,0]
    print("oriented repair: modulo-8 words",word,"norm-probe dyadic bits",bits,flush=True)


def compressed_37_control():
    """Actual silent Q3 degree: exact high-layer orbit sums, not large-degree search."""
    n=3**6*7**4
    M=harmonic_digit(n)
    from sympy import n_order
    def reduced_exponents(d, a, g):
        # Kernel tests use exact orders; the removed prime has odd size.
        while d%49==0 or d%27==0:
            q=7 if d%49==0 else 3
            assert n_order(2,d)==q*n_order(2,d//q)
            if a%q:return []
            d//=q;a//=q
        H=killed_group(d) if d>1 else {0}
        return [63//d*a*g*h%63 for h in H]
    assert 6*M<4*n<7*M
    for g in (1,5,25):
        for eligible,a_values,nonzero in [(lambda d:d>1,(1,3),False),
                                          (lambda d:d%7==0,(1,),True)]:
            ans=poly_with_exponents((i for d in divisors(n) if eligible(d)
                        for a in a_values for i in reduced_exponents(d,a,g)),63)
            if not nonzero:assert poly_div(ans,cyclo(63))[1]==0
            else:
                # The real word is silent, but the mod-4 oriented period is eta_g.
                ref=poly_with_exponents((g*h for h in killed_group(63)),63)
                assert poly_div(ans^ref,cyclo(63))[1]==0
    print("actual compressed silent Q3 degree",n,"has repaired mod-4 period",flush=True)


def silent_prime_square():
    q=643
    n=q*q
    harmonic_digit(n)
    o=137602
    assert isprime(q) and pow(2,o,n)==1 and pow(3,o,n)==1
    assert [pow(2,o//f,n) for f in (2,107,643)] == [413448,121531,160108]
    assert q*(q-1)//o==3
    print("actual silent prime-square quotient",n,3,flush=True)


if __name__ == "__main__":
    diagonal_field()
    genuine_below_degree_control()
    oriented_probe()
    silent_prime_square()
    compressed_37_control()
    test(441, [(1,63),(2,63)])
    test(3249, [(1,171),(2,171)])
    test(13689, [])
    oriented_repair(441)
    test(24649, [(1,157),(2,157)])
    test(221841, [(1,157),(2,157)])
