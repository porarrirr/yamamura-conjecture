"""Exact finite checks of the power-progression second-band witness lemma."""
from sympy import Poly, Symbol, isprime, primerange


def chi(x, p):
    z = pow(x % p, (p-1)//2, p)
    return -1 if z == p-1 else z


def character(nmodr, p, r):
    assert pow(-2, r, p) == 1 and (-2) % p != 1
    return chi((1-pow(-2, nmodr, p))*pow(3, -1, p), p)


def seed(b, M):
    # Bounded search only: the proof uses unrestricted odd prime factors.
    for j in range(4):
        L = M*2**j
        for r in primerange(5, 501):
            r = int(r)
            if pow(b, 2*L, r) != r-1:
                continue
            for z in range(1, 1001, 2):
                p = 2*r*z+1
                if p > b and isprime(p) and pow(-2, r, p) == 1:
                    return L, r, p
    return None


def band(n, p):
    q = 1
    while q*p <= n:
        q *= p
    return q > 1 and 2*q <= n < 3*q


def check_progressions():
    cases = checked = hits = missing = 0
    examples = []
    for b in range(3, 20, 2):
        for M in range(1, 5):
            s = seed(b, M)
            if s is None:
                missing += 1
                continue
            L,r,p = s
            assert r % 4 == 1 and p % 4 == 3 and p > b
            assert pow(b, 2*L, r) == r-1
            for a in range(M):
                cases += 1
                c = pow(b, 2*a, r)
                signs = [character(c, p, r), character(-c % r, p, r)]
                assert sorted(signs) == [-1, 1]
                t0 = signs.index(-1)
                first = None
                for u in range(80):
                    k = a+L*t0+2*L*u
                    if k == 0:
                        continue
                    n = b**(2*k)
                    assert character(n % r,p,r) == -1
                    # Independently evaluate the numerator with the full exponent.
                    assert chi((1-pow(-2,n,p))*pow(3,-1,p),p) == -1
                    checked += 1
                    if band(n,p):
                        hits += 1
                        if first is None:
                            first = k
                if b in (3,5,7,11) and M == 1:
                    examples.append((b,M,a,L,r,p,t0,first))
    print('progressions, exponent checks, band hits, missing seeds:',cases,checked,hits,missing)
    print('examples (b,M,a,L,r,p,t0,first k):',examples)


def check_full_resultants():
    x = Symbol('x')
    cases = ramified = negative = 0
    for n in sorted({b*b for b in range(3,20,2)} | {55,65,105,119,275,3025}):
        for p in ([11] if n == 3025 else primerange(5, 98)):
            p = int(p)
            if not band(n,p):
                continue
            q = 1
            while q*p <= n:
                q *= p
            e = 0
            q0 = q
            while q0 > 1:
                q0 //= p
                e += 1
            # Build q*F_n mod p by the coefficient valuation, not by H_2.
            coef = [0]*(n+1)
            for k in range(1,n+1):
                d,v = k,0
                while d % p == 0:
                    d //= p
                    v += 1
                assert v <= e
                coef[k] = pow(d,-1,p) if v == e else 0
            G = Poly.from_list([1]*n,x,modulus=p)
            A = Poly.from_list(coef[::-1],x,modulus=p)
            got = int(G.resultant(A)) % p
            expected = ((1+pow(2,n,p))*pow(3,-1,p)*pow(pow(2,n-1,p),-1,p))%p
            assert got == expected,(n,p,got,expected)
            cases += 1
            ramified += n % p == 0
            negative += chi(got,p) == -1
    print('full modular resultant checks, ramified, negative:',cases,ramified,negative)


if __name__ == '__main__':
    check_progressions()
    check_full_resultants()
