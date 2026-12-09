from math import lcm
from sympy import Poly, primerange, symbols, resultant, n_order, isprime
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub
from sympy.polys.domains import ZZ
import sys

x = symbols("x")

def phi_coeff(q, a):
    n = q**a
    step = q**(a-1)
    return [int(i % step == 0) for i in range(n-step, -1, -1)]

def vp(n, p):
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def leading(n, p):
    Q = p
    while Q*p <= n:
        Q *= p
    return n//Q

def harmonic(m,p):
    return [pow(j,-1,p) for j in range(m,0,-1)] + [0]

def norm(q,a,n):
    L = lcm(*range(1,n+1))
    A = Poly(L+sum((L//j)*x**j for j in range(1,n+1)),x)
    return int(resultant(Poly.from_list(phi_coeff(q,a),x),A))

checks = singular = 0
for q in primerange(3,24):
    a = 1
    while (n := q**a) <= 1000:
        phi = phi_coeff(q,a)
        for p in primerange(2,n+1):
            if p == q:
                continue
            m = leading(n,p)
            deg = len(gf_gcd(phi,harmonic(m,p),p,ZZ))-1
            f = int(n_order(p,n))
            assert deg % f == 0
            assert not deg or f <= m
            if a % 2 == 0 and deg:
                assert pow(p,q-1,q**(a//2+1)) == 1
            if q == 3:
                assert deg == 0
            if q in (3,5,17) and f % 2:
                assert deg == 0
            checks += 1
            singular += bool(deg)
        a += 1
assert (checks,singular) == (775,0)
print("modular gcd checks:",checks,"singular:",singular)

exact = valuation_checks = 0
for q,a in [(3,1),(3,2),(3,3),(3,4),(5,1),(5,2),(7,1),(7,2),(11,1),(11,2),(13,1)]:
    n = q**a
    R = norm(q,a,n)
    assert R > 1 and R % q != 0
    for p in primerange(2,4*n+1):
        if p == q:
            continue
        v = vp(R,p)
        f = int(n_order(p,n))
        assert v % f == 0
        if p <= n:
            assert not v or f <= leading(n,p)
            if q == 3:
                assert v == 0
            if q in (3,5,17):
                assert v % 2 == 0
        valuation_checks += 1
    exact += 1
assert (exact,valuation_checks) == (11,306)
print("exact resultants:",exact,"valuation checks:",valuation_checks)

prime_teich = eligible = 0
hits = []
for q in primerange(3,1000):
    n = q*q
    for r in range(1,q):
        p = pow(r,q,n)
        if not isprime(p):
            continue
        prime_teich += 1
        assert p != q and pow(p,q-1,n) == 1
        m = leading(n,p)
        f = int(n_order(p,n))
        if f > m:
            continue
        eligible += 1
        H = harmonic(m,p)
        big = gf_gcd(H,gf_sub(gf_pow_mod([1,0],n,H,p,ZZ),[1],p,ZZ),p,ZZ)
        small = gf_gcd(H,gf_sub(gf_pow_mod([1,0],q,H,p,ZZ),[1],p,ZZ),p,ZZ)
        k = len(big)-len(small)
        assert k >= 0 and k % f == 0
        if k:
            hits.append((q,p,m,f,k))
assert (prime_teich,eligible,hits) == (6662,74,[])
print("prime-square scan:",prime_teich,"eligible:",eligible,"singular:",hits)

Rs = [norm(3,i,81) for i in range(1,5)]
for p in (163,25111):
    assert isprime(p)
    v = [vp(R,p) for R in Rs]
    assert v == [0,0,0,1]
    print("n=81, p=",p,"valuations:",v)
print("Python:",sys.version.split()[0])
