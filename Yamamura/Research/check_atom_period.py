"""Exact controls for the Jacobi period at odd conductor indices."""

from math import gcd, prod

from sympy import divisors, factorint, isprime
from sympy.external.gmpy import jacobi


def sign(a, b):
    """Predicted symbol (2^b - 1 | 2^a + 1) with odd positive a, b."""
    if a == 1 or gcd(a, b) > 1:
        return 1
    u = pow(b, -1, 2 * a)
    return -1 if a < 2 * u < 3 * a else 1


def atom(d):
    """Compute the integer Phi_d(-2) from the cyclotomic product."""
    factors = {1: 3}
    for k in divisors(d)[1:]:
        factors[k], rem = divmod(2**k + 1, prod(factors[j] for j in divisors(k)[:-1]))
        assert not rem
    return factors[d]


def indices(d):
    return [d // a for a in divisors(prod(factorint(d)))]



def rank(rows):
    basis = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in basis:
                basis[k] = row
                break
            row ^= basis[k]
    return len(basis)


def bits(values):
    result = 0
    for x in values:
        assert x in (-1, 1)
        result = result * 2 + int(x < 0)
    return result


def matrix_control():
    # Simultaneous independence on a single period.
    L = 3**2 * 5**2 * 7
    D = divisors(L)[1:]
    A = [atom(d) for d in D]
    rows = [bits(jacobi(2**b - 1, a) for a in A) for b in range(1, L+1, 2)]
    assert rank(rows) == len(D) - 1
    assert rank(rows + [bits(jacobi(a, 7) for a in A)]) == len(D)
    print('Jacobi period matrix', L, len(rows), rank(rows))
    # Small prime rows in section 4, and actual second-band rows for n=(3L)^2.
    L = 105
    D = divisors(L)[1:]
    A = [atom(d) for d in D]
    probes = set()
    for b in range(3, L + 1, 2):
        probes.update(factorint(2**b - 1))
    assert all(isprime(p) for p in probes)
    small = [bits(jacobi(a, p) for a in A) for p in sorted(probes)]
    assert rank(small) == len(D)
    print('small prime rows', L, len(small), rank(small))
    n = (3 * L)**2
    D = divisors(n)[1:]
    A = [atom(d) for d in D]
    actual, patterns = [], set()
    for p in range(n // 3 + 1, 39762):
        if not isprime(p):
            continue
        symbols = [jacobi(a, p) for a in A]
        assert prod(symbols) == jacobi(3 * (2**n + 1), p)
        assert 2*p <= n < 3*p
        if 0 not in symbols:
            actual.append(bits(symbols))
            patterns.add(bits(x for x, d in zip(symbols, D) if L % d == 0))
    assert rank(actual) == len(D)
    assert len(patterns) == 128
    print('actual second-band rows', n, len(actual), rank(actual), len(patterns))


def main():
    assert __debug__, 'Use ordinary Python with assertions enabled'
    raw = entries = 0
    for a in range(1, 502, 2):
        for b in range(1, 2 * a, 2):
            assert jacobi(2**b - 1, 2**a + 1) == sign(a, b)
            raw += 1
    print('raw symbols', raw)
    for d in range(3, 502, 2):
        A, support = atom(d), indices(d)
        f = []
        for j in range(d):
            b = 1 + 2 * j
            f.append(jacobi(2**b - 1, A))
            assert f[-1] == prod(sign(a, b) for a in support)
            entries += 1
        if d == 3:
            assert f == [1, 1, 1]
        else:
            for p in factorint(d):
                k = d // p
                assert f[k:] != f[:-k]
    print('period entries', entries)
    # All the sampled positions used by the period argument at (3*5*7)^2.
    r = 105
    A, cs = atom(r**2), divisors(r)
    for i in range(r):
        bit = sum(c < 4 * (i % c) < 3 * c for c in cs)
        assert jacobi(2 ** (1 + 2 * r * i) - 1, A) == (-1) ** bit
    print('three repeated primes', r)
    # #599's exceptional index. Here use the inverse formula alone.
    p = 135433
    assert isprime(p) and pow(-2, 81, p) == 1 and pow(-2, 27, p) != 1
    d = 81 * p**2
    results = [prod(sign(a, b) for a in indices(d)) for b in [1, 163]]
    assert results == [1, -1]
    print('imprimitive control', d, results)
    matrix_control()


if __name__ == '__main__':
    main()
