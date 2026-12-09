"""Finite arithmetic controls; not a verification of Burgess or the asymptotic theorem."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
import sympy as sp


def odd_multiple_count(x, d):
    return (x // d + 1) // 2


def odd_valuation_count(x, p):
    d, sign, ans = p, 1, 0
    while d <= x:
        ans += sign * odd_multiple_count(x, d)
        d *= p
        sign = -sign
    return ans


def valuation(m, p):
    a = 0
    while m % p == 0:
        m //= p
        a += 1
    return a


def bareiss(a):
    a = [row[:] for row in a]
    n, old, sign = len(a), 1, 1
    for k in range(n - 1):
        if not a[k][k]:
            j = next((j for j in range(k + 1, n) if a[j][k]), None)
            if j is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = a[i][j] * pivot - a[i][k] * a[k][j]
                assert v % old == 0
                a[i][j] = v // old
        for i in range(k + 1, n):
            a[i][k] = 0
        old = pivot
    return sign * a[-1][-1]


def actual_norm(n, d):
    x = sp.Symbol('x')
    L = lcm(*range(1, n + 1))
    A = sp.Poly(L + sum((L // k) * x**k for k in range(1, n + 1)), x)
    phi = sp.Poly(sp.cyclotomic_poly(d, x), x)
    h = phi.degree()
    cols = [(A * sp.Poly(x**i, x)).rem(phi) for i in range(h)]
    det = bareiss([[int(c.nth(j)) for c in cols] for j in range(h)])
    assert det == int(sp.resultant(A, phi)) > 0 and det % 2 == 1
    return det


def strip(a, n):
    for p in sp.primerange(2, n + 1):
        p = int(p)
        a //= p**valuation(a, p)
    return a


def signature(a, n):
    return tuple(int(sp.legendre_symbol(a % p, p)) for p in sp.primerange(3, n + 1))


def mass(a, n):
    return sum((Fraction(1, int(p) + 1) for p in sp.primerange(3, n + 1)
                if sp.legendre_symbol(a % p, p) == -1), Fraction(0))


def main():
    rng = Random(396397)
    count = 0
    for n in (7, 17, 31, 49, 83):
        small = list(map(int, sp.primerange(3, n + 1)))
        large = list(map(int, sp.primerange(n + 1, n + 400)))
        for _ in range(40):
            K = prod(rng.sample(large, rng.randrange(1, 4)))
            x = rng.randrange(n + 1, n*n)
            negatives = [p for p in small if sp.legendre_symbol(K % p, p) == -1]
            N = (x + 1) // 2
            nonsmooth = sum(odd_multiple_count(x, int(p)) for p in sp.primerange(n + 1, x + 1))
            assert nonsmooth == sum(any(m % p == 0 for p in sp.primerange(n + 1, m + 1)) for m in range(1, x + 1, 2)) if x < 100 else True
            for p in negatives:
                assert odd_valuation_count(x, p) == sum(valuation(m, p) % 2 for m in range(1, x + 1, 2))
            lower = N - 2*(nonsmooth + sum(odd_valuation_count(x, p) for p in negatives))
            charsum = sum(int(sp.kronecker_symbol(K, m)) for m in range(1, x + 1, 2))
            assert charsum >= lower
            count += 1
    # Exact actual norms, no large-integer factorization.
    for n in (25, 49):
        ds = [int(d) for d in sp.divisors(n) if d > 1]
        A = [actual_norm(n, d) for d in ds]
        R = [strip(a, n) for a in A]
        for a, b in zip(A, R):
            for p in sp.primerange(3, n + 1):
                p = int(p)
                u = a // p**valuation(a, p)
                correction = prod(pow(int(q), valuation(a, int(q)), p)
                                  for q in sp.primerange(2, n + 1) if q != p) % p
                assert u * pow(correction, -1, p) % p == b % p
        assert gcd(*R) == 1
        ms = [mass(R[0], n), mass(R[1], n), mass(prod(R), n)]
        print('actual', n, 'bits', [a.bit_length() for a in A], 'mass', list(map(str, ms)))
        if n == 49:
            assert ms == [Fraction(1, 8), Fraction(2, 15), Fraction(11, 120)]
            assert len({signature(R[0], n), signature(R[1], n), signature(prod(R), n)}) == 3
            assert all(-1 in signature(a, n) for a in [*R, prod(R)])
    # Check exact half-fibre and collision product identities on finite algebra controls.
    checks = 0
    for r in range(1, 6):
        for _ in range(100):
            primes = list(map(int, sp.primerange(101, 200)))[:8]
            cols = [prod(p**rng.randrange(4) for p in primes) for _ in range(r+1)]
            masks = range(1, 1 << r)
            def sf(a):
                return prod(p for p in primes if valuation(a, p) % 2)
            W = sf(prod(cols))
            kernels, budgets = [], []
            for mask in masks:
                left = prod(a for i,a in enumerate(cols) if mask >> i & 1)
                right = prod(a for i,a in enumerate(cols) if not (mask >> i & 1))
                k, c = sf(left), gcd(left, right)
                assert W*c % k == 0
                kernels.append(k)
                budgets.append(c)
            P = prod(p for p in primes if any(k % p == 0 for k in kernels))
            h = 1 << (r-1)
            assert prod(kernels) == P**h
            assert W*lcm(*budgets) % P == 0
            assert W**h * prod(budgets) % prod(kernels) == 0
            checks += 1
    print('PASS', count, 'finite character counts;', checks, 'half-fibre/collision controls; four actual norms')


if __name__ == '__main__':
    main()
