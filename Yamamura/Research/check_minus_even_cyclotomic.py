from math import prod
from sympy import (divisors, factorint, isprime, jacobi_symbol, legendre_symbol,
                   mobius, n_order, primerange, Poly, resultant, symbols)


def phi_minus_two(r):
    num = den = 1
    for d in divisors(r):
        mu = int(mobius(r // d))
        if mu == 1:
            num *= 2**d + 1
        elif mu == -1:
            den *= 2**d + 1
    assert num % den == 0
    return num // den


def band(n, p):
    P = p
    while P*p <= n:
        P *= p
    assert 2*P <= n < 3*P
    return P


def verify(n, r, p, k):
    assert isprime(p) and p >= 5 and n % 4 == 1
    P = band(n, p)
    assert n % r == k % r and n_order(-2 % p, p) == r
    A = (2**k-1)//3
    C = (1 + pow(2, n, p))*pow(3, -1, p) % p
    assert C == -A % p and legendre_symbol(C, p) == -1
    return P


def direct(n, p):
    P = band(n, p)
    x = symbols('x')
    coeffs = [P % p]
    for j in range(1,n+1):
        v, u = 1, j
        while u % p == 0:
            v *= p
            u //= p
        assert P % v == 0
        coeffs.append((P//v)*pow(u, -1, p) % p)
    f = Poly.from_list(coeffs[::-1], x, modulus=p)
    g = Poly.from_list([1]*n, x, modulus=p)
    R = int(resultant(g,f)) % p
    expected = (1+pow(2,n,p))*pow(3,-1,p)*pow(2,-(n-1),p) % p
    assert R == expected
    return int(legendre_symbol(R,p))


def main():
    minus_two = general = factored = 0
    for r in range(3,1001,2):
        fs = factorint(r)
        if max(fs.values()) != 1 or 3 in fs:
            continue
        B = phi_minus_two(r)
        assert B % 8 == 3 and B % 3 != 0
        if all(q % 8 in (1,7) for q in fs):
            assert jacobi_symbol(-1,B) == -1
            minus_two += 1
        for k in range(2,33,2):
            if not all(q % k == 1 for q in fs):
                continue
            A = (2**k-1)//3
            assert B % A == 1 % A and jacobi_symbol(-A,B) == -1
            general += 1
    for r in [q for q in primerange(5,62) if q%8 in (1,7)] + [7*17,7*23]:
        B = phi_minus_two(r)
        f = factorint(B)
        assert prod(p**a for p,a in f.items()) == B
        assert all(isprime(p) for p in f)
        assert any(p%8==3 and a%2 and n_order(-2%p,p)==r for p,a in f.items())
        factored += 1
    cases = [(121,7,43,2),(6241,367,2203,2),(38025,809,14563,2),
             (223729,7,43,2),(7921,13,2731,4),(103041,17,43691,4),
             (7225,29,59,4),(363609,19,174763,6),(90601,17,43691,8),
             (19321,41,83,10)]
    for n,r,p,k in cases:
        P = verify(n,r,p,k)
        print('witness', n,r,p,k,P, 'ramified' if n%p==0 else 'unramified')
    for n,r,p,k in cases[:3]:
        assert isprime((n+1)//2) and 2*((n+1)//2)+1 > n
    assert direct(121,43) == -1
    checks = 0
    for n in range(2*43+1,3*43,2):
        direct(n,43)
        checks += 1
    assert isprime(47) and 49-2 == 47
    assert 2*47+1 > 49//2
    print('PASS',minus_two,general,factored,len(cases),checks+1)


if __name__ == '__main__':
    main()
