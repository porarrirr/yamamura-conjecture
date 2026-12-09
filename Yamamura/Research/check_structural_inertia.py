"""Exact modular checks for structural inertia parity (Python 3.13, SymPy 1.14)."""
from math import lcm, isqrt
from sympy import Poly, Symbol, isprime, primerange

X = Symbol('X')


def critical_lift(n, p, a, depth=3):
    M = p**depth
    z = a
    for _ in range(depth):
        z = (z - (pow(z, n, M)-1)*pow(n*pow(z,n-1,M), -1, M)) % M
    assert z % p == a and pow(z, n, M) == 1
    return z


def value(n, p, z, band, depth=3):
    M = p**depth
    c = p if band else 1
    total, power = c, 1
    for j in range(1, n+1):
        power = power*z % M
        a = pow(j//p, -1, M) if band and j % p == 0 else c*pow(j, -1, M)
        total = (total + a*power) % M
    return total


def valuation(a, p):
    assert a != 0, 'increase precision'
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k


def harmonic_and_critical(n, p):
    m = n//p
    h = Poly.from_list([pow(j,-1,p) for j in range(m,0,-1)]+[0],X,modulus=p)
    c = h.gcd(Poly(X**n-1,X,modulus=p))
    if c.eval(1) % p == 0:
        c = c.exquo(Poly(X-1,X,modulus=p))
    return h, c


def verify_case(n, p, expected, hard=False):
    assert n % 2 and isprime(p) and p >= 5 and n % p
    if hard:
        s = isqrt(n)
        assert s*s == n and n//(1 << (n.bit_length()-3)) == 6
    band = p < n
    if band:
        assert p*p > n
        h,c = harmonic_and_critical(n,p)
        assert h.gcd(h.diff()).degree() == 0
    else:
        f = Poly.from_list([pow(j,-1,p) for j in range(n,0,-1)]+[1],X,modulus=p)
        c = f.gcd(f.diff())
    # Every geometric singular residue is listed, all linear in these examples.
    assert c.degree() == len(expected)
    assert len({a for a,k in expected}) == len(expected)
    for a,k in expected:
        assert a not in (0,1) and c.eval(a) % p == 0
        z = critical_lift(n,p,a)
        assert valuation(value(n,p,z,band),p) == k
    return sum(k for a,k in expected) % 2


def main():
    cases = [(25,11,[(9,1)],True), (441,43,[(13,1)],True),
             (441,103,[(46,1)],True), (441,127,[(17,1)],True),
             (841,59,[(41,1)],True), (1681,83,[(70,1)],True),
             (3249,229,[(53,1)],True), (3481,827,[(625,1)],True),
             (25,751,[(80,1)],True), (441,491,[(176,1)],True),
             (99,19,[(7,1),(17,1)],False), (195,31,[(14,2)],False),
             (451,23,[(4,2)],False), (25,17,[],True)]
    results = []
    for n,p,roots,hard in cases:
        parity = verify_case(n,p,roots,hard)
        results.append(parity)
        print(n,p,roots,'odd inertia' if parity else 'even inertia')
    assert results == [1]*10+[0]*4
    # Independent exact discriminants are controls only, not the proof of inertia.
    for n,p,roots,hard in cases:
        if n != 25:
            continue
        L = lcm(*range(1,n+1))
        f = Poly.from_list([L//j for j in range(n,0,-1)]+[L],X)
        assert valuation(abs(int(f.discriminant())),p)%2 == sum(k for a,k in roots)%2
    print('PASS: 14 modular profiles; 3 independent exact discriminant parity controls')
    primes = list(primerange(8,49))
    assert len(primes) == 11
    for p in primes:
        h,c = harmonic_and_critical(49,p)
        assert c.degree() == 0
        assert h.gcd(h.diff()).degree() == (1 if p == 13 else 0)
    print('PASS: n=49 restricted-route obstruction at all 11 primes')


if __name__ == '__main__':
    main()
