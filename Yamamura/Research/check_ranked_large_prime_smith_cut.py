"""Exact arithmetic controls for the ranked large-prime collision bound."""
import math
import sympy as sp


def parity_rank(rows):
    basis = {}
    for a in rows:
        while a:
            j = a.bit_length() - 1
            if j in basis:
                a ^= basis[j]
            else:
                basis[j] = a
                break
    return len(basis)


def actual_norms(n):
    x = sp.Symbol('x')
    L = math.lcm(*range(1, n + 1))
    A = sp.Poly(L + sum((L // k) * x**k for k in range(1, n + 1)), x)
    out = []
    for d in sp.divisors(n)[1:]:
        phi = sp.Poly(sp.cyclotomic_poly(d, x), x)
        direct = int(phi.resultant(A))
        coeff = [0] * d
        coeff[0] = L
        for k in range(1, n + 1):
            coeff[k % d] += L // k
        reduced = sp.Poly.from_list(coeff[::-1], x)
        assert direct == int(phi.resultant(reduced.rem(phi))) > 0
        out.append(direct)
    return out


def normalized(R, p):
    v = 0
    while R % p == 0:
        R //= p
        v += 1
    return v, R % p


def chi(a, p):
    assert a % p
    return int(pow(a % p, (p - 1) // 2, p) == p - 1)


def least_rough_integer(n, primes, signature):
    # Search all positive integers > 1 coprime to all primes <= n.
    # This is a relaxation of squarefreeness, so the result is a valid lower bound.
    for D in range(n + 2, 2_000_000, 2):  # n odd; start at next odd integer
        if any(D % p == 0 for p in primes):
            continue
        if tuple(chi(D, p) for p in primes) == signature:
            return D
    raise AssertionError('search bound too small')


def main():
    n = 49  # hard third dyadic quarter, existing solved control
    norms = actual_norms(n)
    primes = list(sp.primerange(3, n + 1))
    assert all(normalized(R, p)[0] % 2 == 0 for R in norms for p in [2] + primes)
    rows = [sum(chi(normalized(R, p)[1], p) << i for i, R in enumerate(norms))
            for p in primes]
    assert parity_rank(rows) == 2
    assert [(p, row) for p, row in zip(primes, rows) if row] == [(11, 3), (19, 2), (23, 1)]
    minima = [least_rough_integer(n, primes, tuple(bin(row & a).count("1") % 2 for row in rows))
              for a in (1, 2, 3)]
    assert minima == [67999, 170101, 144589]
    assert all(all(v == 1 for v in sp.factorint(D).values()) for D in minima)
    product = math.prod(minima)
    ceil_root = math.isqrt(product - 1) + 1
    assert ceil_root == 40895199 > max(minima)
    assert math.gcd(*norms) == 1
    print('actual n=49: zero small valuation parity; unit rank=2; minima=', minima,
          '; large support product >=', ceil_root, '; gcd(R_7,R_49)=1')
    # Independent finite linear-functional count underlying the product identity.
    for r in range(1, 10):
        for row in range(1, 1 << r):
            assert sum(bin(row & a).count("1") % 2 for a in range(1, 1 << r)) == 1 << (r - 1)
    print('PASS: exact resultant comparisons, rough integer search and binary counts')


if __name__ == '__main__':
    main()
