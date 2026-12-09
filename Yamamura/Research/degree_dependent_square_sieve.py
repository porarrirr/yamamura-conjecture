"""Exact finite checks of monomial-resultant and degree-dependent sieve lemmas.
Not a proof of the analytic estimates or of the full conjecture.
Python 3.13.5; SymPy 1.14.0 for exact resultant/discriminant checks.
"""
from math import isqrt
import sympy as sp


def det_mod(matrix, p):
    a = [row[:] for row in matrix]
    result = 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            result = -result
        pivot = a[i][i] % p
        result = result * pivot % p
        inv = pow(pivot, -1, p)
        for j in range(i + 1, len(a)):
            c = a[j][i] * inv % p
            if c:
                for k in range(i + 1, len(a)):
                    a[j][k] = (a[j][k] - c * a[i][k]) % p
    return result % p


def norm_direct(n, p, q):
    # Reduce the exact rational coefficients of q F_n in Z_(p), independently.
    from fractions import Fraction
    coeff = [0] * n
    for k in range(n + 1):
        a = Fraction(q, k if k else 1)
        assert a.denominator % p
        coeff[k % n] = (coeff[k % n] + a.numerator * pow(a.denominator, -1, p)) % p
    # Matrix for multiplication on basis 1, X, ..., X^(n-2) mod G_n.
    return det_mod([[(coeff[(i-j) % n] - coeff[(n-1-j) % n]) % p
                    for j in range(n-1)] for i in range(n-1)], p)


def v_unit(value, p):
    num, den = map(int, sp.fraction(value))
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v, num * pow(den, -1, p) % p


def square_local(value, p):
    v, u = v_unit(value, p)
    return v % 2 == 0 and pow(u, (p-1)//2, p) == 1


def power_cases(n):
    for p in map(int, sp.primerange(3, n+1)):
        q = p
        while q*p <= n:
            q *= p
        if q <= n < 2*q:
            yield p, q


def verify_small():
    x = sp.Symbol('x')
    det_checks = disc_checks = ramified = higher_power = witnesses = 0
    for n in range(5, 102, 4):
        # Independent determinant from qF_n coefficients.
        D = None
        if n <= 45:
            D = sp.discriminant(1 + sum(x**k / k for k in range(1, n+1)), x)
            assert D != 0
        for p, q in power_cases(n):
            assert norm_direct(n, p, q) == 1, (n,p,q)
            det_checks += 1
            ramified += (n % p == 0)
            higher_power += (q > p)
            if D is not None:
                expected = square_local(sp.Integer(n), p)
                assert square_local(D,p) == expected, (n,p,q,D)
                disc_checks += 1
                witnesses += not expected
    print(f'determinants={det_checks}, ramified={ramified}, higher_power={higher_power}; exact discriminant local comparisons={disc_checks}, nonsquare={witnesses}')


def band(X):
    # E in [X, floor(3X/2)] with n=1 mod 4 must have square residues
    # at primes p with 3X/4 < p^2 <= X. Zero is deliberately allowed.
    hi = 3*X//2
    primes = [int(p) for p in sp.primerange(3, isqrt(X)+1) if 4*int(p)**2 > 3*X]
    E = list(range(X + (1-X)%4, hi+1, 4))
    initial = len(E)
    for p in primes:
        assert p*p <= X and hi < 2*p*p
        residues = {k*k % p for k in range((p+1)//2)}
        E = [n for n in E if n % p in residues]
    squares = [n for n in range(X + (1-X)%4, hi+1, 4) if isqrt(n)**2 == n]
    assert set(squares).issubset(E)
    nonsquares = [n for n in E if isqrt(n)**2 != n]
    print(f'X={X}, primes={len(primes)}, initial={initial}, survivors={len(E)}, squares={len(squares)}, nonsquares={len(nonsquares)}, first nonsquares={nonsquares[:10]}')
    return E


if __name__ == '__main__':
    verify_small()
    for X in [10**3, 10**4, 10**5, 10**6, 10**7]:
        band(X)


def finite_coverage(limit):
    # Non-square degrees only. Common primes have a single surviving monomial
    # for every n in the current interval. Any survivor is individually tested.
    checked = 0
    unmatched = []
    X = 5
    square_prime_tests = prime_tests = 0
    while X <= limit:
        hi = min(limit, 3*X//2)
        E = [n for n in range(X+(1-X)%4,hi+1,4) if isqrt(n)**2 != n]
        checked += len(E)
        for p0 in sp.primerange(3,isqrt(X)+1):
            p = int(p0)
            if 2*p*p <= hi:
                continue
            square_prime_tests += 1
            residues = {k*k % p for k in range((p+1)//2)}
            E = [n for n in E if n % p in residues]
            if not E:
                break
        p = int(sp.nextprime(max(2,hi//2)))
        while E and p <= X:
            prime_tests += 1
            E = [n for n in E if pow(n%p,(p-1)//2,p) != p-1]
            p = int(sp.nextprime(p))
        for n in E:
            if not any(not square_local(sp.Integer(n),p) for p,q in power_cases(n)):
                unmatched.append(n)
        X = hi+1
    print(f'limit={limit}, nonsquare degrees={checked}, shared p^2 tests={square_prime_tests}, shared p tests={prime_tests}, unmatched={unmatched}')


if __name__ == '__main__':
    finite_coverage(10**7)


def square_degree_unit(n, p):
    # Independent quotient determinant for the compressed odd-prime criterion
    # of draft #2. No Euclidean resultant implementation is shared with #2.
    q = 1
    while q*p <= n:
        q *= p
    d = n
    while d % p == 0:
        d //= p
    h = [int(q == 1)] + [pow(i, -1, p) for i in range(1, n//q+1)]
    if d != n and sum(h) % p == 0:
        return 0
    m = len(h)-1
    lc = h[-1]
    monic = [v*pow(lc,-1,p)%p for v in h]

    def reduce(a):
        a = list(a)
        for k in range(len(a)-1,m-1,-1):
            c = a[k]%p
            for j in range(m):
                a[k-m+j] = (a[k-m+j]-c*monic[j])%p
        return (a[:m]+[0]*m)[:m]

    def add(a,b):
        return [(x+y)%p for x,y in zip(a,b)]

    def mul(a,b):
        c = [0]*(2*m-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j] = (c[i+j]+x*y)%p
        return reduce(c)

    one, xx = reduce([1]), reduce([0,1])
    def pair(k):
        if k == 0:
            return one,[0]*m
        a,b = pair(k//2)
        a2,b2 = mul(a,a),add(b,mul(a,b))
        if k%2:
            return mul(a2,xx),add(b2,a2)
        return a2,b2

    g = pair(d)[1]
    cols = []
    for i in range(m):
        cols.append(g)
        g = mul(g,xx)
    r = pow(lc,d-1,p)*det_mod([list(row) for row in zip(*cols)],p)%p
    # n is an odd square: its p-free part d is a square, and disc sign is +.
    return r


def squares_coverage(limit, pmax=257):
    ps = list(map(int,sp.primerange(3,pmax+1)))
    checks = 0
    for t in range(3,12,2):
        n = t*t
        for p in ps[:12]:
            q=1
            while q*p <= n:
                q*=p
            assert square_degree_unit(n,p) == norm_direct(n,p,q),(n,p,q)
            checks += 1
    unmatched = []
    largest = 0
    tested = 0
    for t in range(3,isqrt(limit)+1,2):
        n=t*t
        tested+=1
        for p in ps:
            u=square_degree_unit(n,p)
            if pow(u,(p-1)//2,p)==p-1:
                largest=max(largest,p)
                break
        else:
            unmatched.append(n)
    print(f'square limit={limit}, tested={tested}, largest witness={largest}, unmatched={unmatched}, independent determinant checks={checks}')


if __name__ == '__main__':
    squares_coverage(10**7)
