#!/usr/bin/env python3
"""Exact arithmetic for the real cubic Hilbert reciprocity reduction.

No degrees or primes are searched for a nonsquare witness. The two explicit
norm certificates are fixed. Optional below-degree audit tests only the small
support that can reach the selected cubic branches at the single degree 223².
"""
from argparse import ArgumentParser
from math import gcd, isqrt, prod

from flint import fmpz_poly, nmod_poly
from sympy import Poly, Symbol, primerange


def period_data(d):
    if d == 91:
        # Local generators 3 mod 7 and 2 mod 13; invert the product so
        # the image of 3 in the diagonal cubic advances the period index.
        local = [{pow(g,j,p):j%3 for j in range(p-1)}
                 for p,g in ((7,3),(13,2))]
        def label(a):
            return 2*(local[0][a%7]+local[1][a%13])%3
        cosets = [{a for a in range(1,d) if gcd(a,d)==1 and label(a)==i}
                  for i in range(3)]
        X = fmpz_poly([0,1])
        phi = sum(X**(7*j) for j in range(13))//fmpz_poly([1]*13)
        mu = 1
    else:
        assert all(d % j for j in range(2,isqrt(d)+1))
        assert len({pow(3,j,d) for j in range(d-1)})==d-1
        cosets = [{pow(3,3*j+i,d) for j in range((d-1)//3)} for i in range(3)]
        phi = fmpz_poly([1]*d)
        mu = -1
    assert 2 in cosets[0] and 3 in cosets[1] and d-1 in cosets[0]
    eta = [fmpz_poly([int(j in c) for j in range(d)])%phi for c in cosets]
    return cosets,phi,eta,mu


def exact_norm(d,data):
    _,phi,eta,mu = data
    if d == 31:
        probes = [1+b for b in eta]
        sign,depth,zero_index = -1,1,0
    elif d == 91:
        probes = [1+2*eta[i]+eta[(i+2)%3] for i in range(3)]
        sign,depth,zero_index = 1,3,2
    else:
        assert d == 223
        probes = [1-eta[i]-2*eta[(i+1)%3] for i in range(3)]
        sign,depth,zero_index = 1,3,0
    assert sum(eta)%phi == mu
    assert sum(eta[i]*eta[(i+1)%3] for i in range(3))%phi == (1-d)//3
    assert prod(probes)%phi == sign*2**depth
    assert [int(c)%2 for c in probes[0]] == [int(c)%2 for c in 1+eta[zero_index]]
    tr = int((sum(probes)%phi)[0])
    s = int((sum(probes[i]*probes[(i+1)%3] for i in range(3))%phi)[0])
    N = sign*2**depth
    expected = {31:(18,16,97,2**16*31**2),
                91:(158,-64,6049,2**26*91**2),
                223:(422,-64,44329,2**22*7**2*223**2)}[d]
    b,c,e,disc = expected
    assert (-2*s,-8*N,s*s-4*N*tr)==(b,c,e)
    T = Symbol("T")
    assert Poly(T**4+b*T**2+c*T+e,T).discriminant()==disc
    return depth,zero_index


def dyadic_profile(d,data,zero_index):
    cosets,phi,_,_ = data
    F = nmod_poly([int(c)%2 for c in phi],2)
    factors = F.factor()[1]
    f,b = factors[0]
    assert b==1
    X = nmod_poly([0,1],8)
    ff = nmod_poly([int(t) for t in f],8)
    z = X.pow_mod(2**f.degree(),ff)
    assert z.pow_mod(d,ff)==1
    for q in primerange(2,d+1):
        if d%q==0:
            assert z.pow_mod(d//q,ff)!=1
    xpow = [z.pow_mod(a,ff) for a in range(d)]
    units = []
    digits = []
    for coset in cosets:
        eta = sum((xpow[a] for a in coset),X*0)
        residue = nmod_poly([int(c)%2 for c in eta],2)
        assert residue==0 or residue==1
        digits.append(int(residue[0]))
        norm = X**0
        for a in coset:
            # x = z^(2^(k-2)), with multiplier in the cube subgroup.
            b = 1+2*(xpow[-2*a%d]-xpow[2*a%d]) \
                  +4*(xpow[-3*a%d]+xpow[-a%d]+xpow[a])
            norm = (norm*b)%ff
        assert norm==1 or norm==5
        units.append(int(norm[0]))
    assert sorted(digits)==[0,0,1]
    assert sorted(units)==[1,5,5]
    assert units==[1+4*((digits[i]+digits[(i+1)%3])%2) for i in range(3)]
    shifts = {(digits.index(1)-zero_index-g)%3:g for g in range(3)}
    # Exponents of the two conjugates giving the odd dyadic pairing.
    ratio = shifts[units.index(5)],shifts[units.index(1)]
    return tuple(units),ratio


def higher_coset_vanishes(d,cosets,phi):
    modulus=d*d
    a=[0]*(d*phi.degree()+1)
    for j,c in enumerate(phi):
        a[d*j]=int(c)%2
    lifted_phi=nmod_poly(a,2)
    for c in cosets:
        for e in (3,4):
            b=[0]*modulus
            for a in c:
                for k in range(d):
                    b[(e*(a+k*d))%modulus] ^= 1
            assert nmod_poly(b,2)%lifted_phi==0


def smaller_support():
    q,n=223,223**2
    tested=0
    for p in primerange(3,n+1):
        if p==q or pow(p,37,q)!=1:
            continue
        Q=p
        while Q*p<=n:
            Q*=p
        b=n//Q
        f=1 if p%q==1 else 37
        if b-1<f:
            continue
        tested+=1
        X=nmod_poly([0,1],p)
        K=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
        G=K.gcd(X.pow_mod(n,K)-1)
        if not G(1):
            G//=X-1
        assert G.degree()==0
    assert tested==44
    return tested


def main():
    p=ArgumentParser()
    p.add_argument("--below-degree",action="store_true")
    args=p.parse_args()
    for d in (31,91,223):
        data=period_data(d)
        depth,zero=exact_norm(d,data)
        profile,ratio=dyadic_profile(d,data,zero)
        higher_coset_vanishes(d,*data[:2])
        print(d,"unique S-unit dyadic depth",depth,"norm profile",profile,
              "ratio conjugates",ratio)
    for n in (223**2,637**2,31**6):
        M=1<<(n.bit_length()-1)
        assert 6*M<=4*n<7*M
    if args.below_degree:
        print("below-degree eligible gcds with no contacts:",smaller_support())


if __name__=="__main__":
    main()
