"""Exact checks for harmonic-lattice-lower-bound.md. Standard library only."""
from math import gcd, isqrt
from platform import python_version

from check_harmonic_repeated_depth import data, mul, primitive_lift, resultant, value


def reduce_upper(f, q):
    n, d = q*q, q*(q-1)
    c = [0]*n
    for j, b in enumerate(f):
        c[j % n] += b
    return [c[j]-c[d+j % q] for j in range(d)]


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def harmonic_residues(q):
    n = q*q
    a, _ = data(q)
    L = a[0]
    M = 1
    r = [0]*(n-q)
    for p in range(q+1, n+1):
        if not prime(p):
            continue
        f = [0]*(n+1)
        for j in range(1, n//p+1):
            f[p*j] = (L//p)*pow(j, -1, p) % p
        t = reduce_upper(f, q)
        r = [b+M*((u-b)*pow(M, -1, p) % p) for u, b in zip(t, r)]
        M *= p
    assert r == [b % M for b in reduce_upper(a, q)]
    print('CRT', q, 'bits', M.bit_length())
    return M, r


def test_power():
    q, p, k = 5, 751, 31
    n, d = q*q, q*(q-1)
    a, _ = data(q)
    M, r = harmonic_residues(q)
    assert prime(p) and p % n == 1 and resultant([1]*q, a) % p == 0
    m = p**(2*k)
    z = primitive_lift(q, p, 2*k)
    # The vector v is a multiple of the idempotent at z modulo m.
    v = [(pow(z, -j, m)-pow(z, -d-j % q, m)) % m for j in range(d)]
    # Certificate found by LLL on the rows v/v[0] (mod m), m*e_1,...,m*e_(d-1).
    c = -int(
        "42769049320260213702354135851605605429242769729737169328018072295428610338854096"
        "90980021954437638997950676637319192640849259386080556125498093492970897202531143419989726"
    )
    h = [(c*b*pow(v[0], -1, m)+m//2) % m-m//2 for b in v]
    assert gcd(c, p) == 1 and sum(map(abs, h))**d*m <= (2*d*m)**d
    assert value(h, z, p) != 0
    assert all(value(h, pow(z, j, m), m) == 0
               for j in range(2, n) if j % q)
    # All conjugate tests use a common embedding bound for h/m.
    H = sum(a)
    results = []
    for j in range(1, n):
        if j % q == 0:
            continue
        t = [0]*n
        for i, b in enumerate(h):
            t[i*j % n] = b
        b = reduce_upper(t, q)
        w = [u*pow(m, -1, M) % M for u in reduce_upper(mul(b, r), q)]
        D = max(min(u, M-u) for u in w)
        assert D**d*m > (4*d*H)**d
        assert value(a, pow(z, pow(j, -1, n), m), p) != 0
        results.append(D)
    print('P^k', k, 'places', len(results), 'M', M,
          'min D', min(results), 'max D', max(results))


if __name__ == '__main__':
    print(python_version())
    test_power()
    for q0 in (3, 7, 11, 13, 17, 19, 23, 29, 31):
        harmonic_residues(q0)
