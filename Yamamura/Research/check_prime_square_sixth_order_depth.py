"""Exact arithmetic controls for the depth-six prime-square candidate.

Requires Python >=3.9 and SymPy. The tests do not verify the general
q-adic trace proof or the analytic mass inequality.
"""
from math import gcd, lcm, isqrt
import sympy as sp

X = sp.Symbol('X')


def vp(a, p):
    assert a != 0
    a = abs(a)
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k


def normalized_norm(q, d, k=6):
    """Independent integer resultant of coefficient residues of q² F_(q²)."""
    M = q**k
    n = q*q
    c = [q*q % M]
    for j in range(1, n+1):
        v = vp(j, q)
        c.append(q**(2-v)*pow(j//q**v, -1, M) % M)
    a = [0]*d
    for j, v in enumerate(c):
        a[j % d] = (a[j % d]+v) % M
    phi = sp.Poly(sp.cyclotomic_poly(d, X), X)
    A = sp.Poly.from_list(a[::-1], X).rem(phi)
    A = sp.Poly.from_list([int(t) % M for t in A.all_coeffs()], X)
    return int(phi.resultant(A)) % M


def actual_norm(q, d):
    n = q*q
    L = lcm(*range(1, n+1))
    c = [L] + [L//j for j in range(1, n+1)]
    a = [0]*d
    for j, v in enumerate(c):
        a[j % d] += v
    phi = sp.Poly(sp.cyclotomic_poly(d, X), X)
    A = sp.Poly.from_list(a[::-1], X).rem(phi)
    return int(phi.resultant(A))


def strip_test(q):
    n = q*q
    M = q**6
    U, V = actual_norm(q, q), actual_norm(q, n)
    assert U > 0 and V > 0 and gcd(U*V, q) == 1
    u = lcm(*range(1, n+1))//n
    assert U % M == pow(u, q-1, M)*normalized_norm(q, q) % M
    assert V % M == pow(u, q*(q-1), M)*normalized_norm(q, n) % M
    H = sum(pow(i, -1, M) for i in range(1,q)) % M
    small = 1
    Us, Vs = U, V
    for p in map(int, sp.primerange(2, n+1)):
        e = vp(V, p)-vp(U, p)
        if p != q:
            small = small*pow(p, -e, M) % M
        Us //= p**vp(U,p)
        Vs //= p**vp(V,p)
    z = Vs*pow(Us,-1,M) % M
    assert z == pow(U,q-1,M)*(1-2*q**3*H)*small % M
    print('stripped actual ratio', q, z, 'mod', M)


def main():
    for q in [5,7,11,13,17,19,23]:
        M = q**6
        H = sum(pow(i, -1, M) for i in range(1,q)) % M
        lo = normalized_norm(q,q)
        hi = normalized_norm(q,q*q)
        M5 = q**5
        assert lo % M5 == (1+(q-1)*q*q+(q-1)*q*H+(q-1)*(q-2)//2*q**4)%M5
        assert hi % M5 == (1+(q-1)*q**3-q*q*H)%M5
        ratio = hi*pow(pow(lo,q,M),-1,M)%M
        assert ratio == (1-2*q**3*H)%M
        print('normalized resultant', q, ratio, 'mod', M)
    for q in [5,7]:
        strip_test(q)
    lte_count = 0
    pair_count = 0
    for q in [5,7,11,13,17,19,23]:
        for p in map(int, sp.primerange(2,100)):
            if p == q:
                continue
            w = vp(p**(q-1)-1,q)
            for e in [-2*q*q,-q,-2,-1,1,2,q,2*q*q]:
                d = w+vp(abs(e),q)
                modulus = q**(d+1)
                a = pow(p,(q-1)*e,modulus)
                assert a % q**d == 1 and a != 1
                lte_count += 1
        for m in [2,3,4,6]:
            upper = isqrt(q**m)
            primes = list(map(int, sp.primerange(2,upper+1)))
            for B in map(int, sp.divisors(q-1)):
                if B % 2 == 0:
                    continue
                candidates = [p for p in primes if p != q and
                    int(sp.n_order(p,q)) == B and pow(p,B,q**m) == 1]
                products = [p*r for i,p in enumerate(candidates) for r in candidates[i:]]
                assert len(set(products)) == len(products)
                assert len(set(t%q**m for t in products)) == len(products)
                assert len(products) <= B
                pair_count += 1
    print('signed LTE controls:', lte_count, 'subgroup pair controls:', pair_count)
    print('PASS')


if __name__ == '__main__':
    main()
