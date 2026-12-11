#!/usr/bin/env python3
"""Exact finite controls: primitive factors, opposite signs, and true Band-2 folds."""
from fractions import Fraction
from math import prod
from sympy import Poly, Symbol, factorint, isprime, primerange

X = Symbol("X")


def sign(z, p):
    z %= p
    return 0 if not z else (1 if pow(z,(p-1)//2,p)==1 else -1)


def probe(l):
    raw = (2**l+1)//3
    assert 3*raw == 2**l+1 and raw%12 in (7,11)
    fs = factorint(raw)
    assert raw == prod(p**v for p,v in fs.items())
    assert all(isprime(p) for p in fs)
    p = min(p for p,v in fs.items() if p%4==3 and v%2==1)
    assert p != 3 and pow(p-2,l,p)==1 and (p-2)%p!=1
    return p


def geom(a, n, p):
    return (pow(a,n,p)-1)*pow(a-1,-1,p)%p


def full_resultant(n, p, w):
    g = Poly.from_list([1]*n, X, modulus=p)
    a = [0]*n
    a[0] = w%p
    for i in range(1,n+1):
        j,d=i,1
        while j%p==0:
            j//=p
            d*=p
        a[i%n] = (a[i%n]+w//d*pow(j,-1,p))%p
    return int(g.resultant(Poly.from_list(a[::-1],X,modulus=p)))%p


def main():
    checks=folds=0
    used=set()
    for l in [q for q in primerange(5,102) if q%4==1]:
        p=probe(l)
        assert p not in used
        used.add(p)
        a=p-2
        residues = {q*q%l for q in range(1,l)}
        signs = [sign(geom(a,z,p),p) for z in residues]
        assert signs.count(-1)==signs.count(1)==(l-1)//4
        for z in residues:
            assert sign(geom(a,z,p),p)==-sign(geom(a,l-z,p),p)
            assert geom(a,z,p)==sum(pow(a,i,p) for i in range(z))%p
            checks+=1
        if p>100:
            continue
        for s in range(3,38,2):
            n=s*s
            w=1
            while w*p<=n:
                w*=p
            if w>1 and 2*w<=n<3*w:
                r=full_resultant(n,p,w)
                assert r==geom(a,n,p)*pow(pow(2,-1,p),n-1,p)%p
                folds+=1
    # Rational enclosure of the global fifth-root exception constant.
    # delta>981/10000, sqrt(7/4)<1323/1000, pi>3.14.
    bound=2/Fraction(314,100)**2*(Fraction(1,3)+Fraction(1323,1000)/(9*Fraction(981,10000)))
    assert bound<Fraction(38,100)
    assert folds
    print(f"{len(used)} distinct certified primes; {checks} opposite-sign checks; {folds} direct full folds")


if __name__=="__main__":
    main()
