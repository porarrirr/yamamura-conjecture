"""Independent exact arithmetic controls for residual rainbow forest lemma."""
import itertools as it
import math
import random
import sympy as sp


def rank(rows):
    piv = {}
    for row in rows:
        while row:
            b = row.bit_length() - 1
            if b in piv:
                row ^= piv[b]
            else:
                piv[b] = row
                break
    return len(piv)


def test_algebra():
    rng = random.Random(396397)
    count = 0
    for _ in range(250):
        t, k, m = rng.randrange(2, 6), rng.randrange(1, 5), rng.randrange(1, 7)
        rows = [rng.randrange(1 << t) for _ in range(m)]
        rows = [x ^ (bin(x).count("1") % 2) for x in rows]
        chars = [rng.randrange(1 << k) for _ in range(m)]
        b = [0] * k
        for row, c in zip(rows, chars):
            for j in range(k):
                if c >> j & 1:
                    b[j] ^= row
        r = rank(b)
        found = False
        for ids in it.combinations(range(m), r):
            if rank([rows[i] for i in ids]) != r or rank([chars[i] for i in ids]) != r:
                continue
            pairs = [[(1 << u) | (1 << v) for u, v in it.combinations(range(t), 2)
                      if rows[i] >> u & 1 and rows[i] >> v & 1] for i in ids]
            if any(rank(e) == r for e in it.product(*pairs)):
                found = True
                break
        assert found
        count += 1
    print('algebra rank/forest controls:', count)


def strip(n, primes):
    for p in primes:
        while n % p == 0:
            n //= p
    return n


def actual_norms(n):
    x = sp.Symbol('x')
    L = math.lcm(*range(1, n + 1))
    A = sp.Poly(L + sum((L // j) * x**j for j in range(1, n + 1)), x)
    return [int(A.rem(phi).resultant(phi)) for d in sp.divisors(n)[1:]
            for phi in [sp.Poly(sp.cyclotomic_poly(d, x), x)]]


def test_actual():
    n, ell = 49, 11
    R = actual_norms(n)
    assert all(v > 0 for v in R)
    U = [strip(v, list(sp.primerange(2, n+1))) for v in R]
    assert U == R
    assert [int(sp.legendre_symbol(v % ell, ell)) for v in U] == [-1, -1]
    assert math.gcd(*U) == 1
    assert rank([3]) == 1
    assert math.gcd(*U) < int(sp.nextprime(n))
    x = sp.Symbol('x')
    L = math.lcm(*range(1, n+1))
    A = sp.Poly(L + sum((L // j)*x**j for j in range(1,n+1)),x)
    G = sp.Poly(sum(x**j for j in range(n)),x)
    assert int(A.rem(G).resultant(G)) == math.prod(R)
    assert math.isqrt(math.prod(R))**2 != math.prod(R)
    q = 88725463
    assert all(q % k for k in range(2, math.isqrt(q)+1))
    assert R[0] % q == 0 and R[0] % (q*q) != 0 and R[1] % q != 0
    print('explicit above-degree witness:', q)
    print('actual n=49, residual bits:', [v.bit_length() for v in U], 'signs [-1,-1], gcd 1')


if __name__ == '__main__':
    test_algebra()
    test_actual()
