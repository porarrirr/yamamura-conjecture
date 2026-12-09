#!/usr/bin/env python3
"""Exact synthetic square and nonsquare normalized norms near the actual Q3 n=25."""
from math import gcd, isqrt, lcm
from random import Random

from flint import fmpq_poly, fmpz_mod_poly_ctx, fmpz_poly
from sympy import primitive_root, sqrt_mod

N = 25
F5 = [1] * 5
F25 = [int(j % 5 == 0) for j in range(21)]
PSI = [1] * N
L = lcm(*range(1, N + 1))
A = [L] + [L // i for i in range(1, N + 1)]
LOCAL = [(2, 16), (53, 4)]


def product_at(poly, constructor):
    z5, z25 = constructor(F5), constructor(F25)
    return z5.resultant(poly % z5) * z25.resultant(poly % z25)


def sig(c, j, factory, phi):
    x = factory([0, 1])
    e = pow(2, j, N)
    a = factory([0])
    for v in reversed(c.coeffs()):
        a = (a * (x**e % phi) + v) % phi
    return a


def field_norm(c, size, factory, phi):
    a = factory([1])
    for j in range(size):
        a = a * sig(c, j, factory, phi) % phi
    assert a.degree() <= 0
    return a[0]


def field_inverse(c, factory, phi, inverse_scalar):
    a = factory([1])
    for j in range(1, 20):
        a = a * sig(c, j, factory, phi) % phi
    z = a * c % phi
    assert z.degree() == 0
    return a * inverse_scalar(z[0])


def local_parameters(p, k):
    assert pow(p, 10, N) != 1 and pow(p, 4, N) != 1
    m = p**k
    C = fmpz_mod_poly_ctx(m)
    phi = C(F25)
    x, t = C([0, 1]), C([0, 1]) + C([0, 1])**24
    t %= phi
    assert sig(t, 10, C, phi) == t
    a5 = (C(A) % C(F5)).inflate(5) % phi
    w = C(A) * a5 % phi
    s = int(sqrt_mod(int(field_norm(w, 20, C, phi)), m))
    assert gcd(s, p) == 1

    def realize(d):
        return d.compose_mod(t, phi)

    h = None
    for i in range(10):
        z = t.pow_mod(i, phi)
        trace = sum((sig(z, j, C, phi) for j in range(10)), C([0]))
        assert trace.degree() <= 0
        r = int(trace[0]) % p
        if r:
            h = C([0] * i + [pow(r, -1, p)])
            break
    assert h is not None
    rng = Random(25 + p)
    for _ in range(10000):
        dc = C([rng.randrange(p) for _ in range(10)])
        if int(field_norm(realize(dc), 10, C, phi)) % p == s % p:
            break
    else:
        raise AssertionError("no initial norm lift")
    for j in range(1, k):
        v = int(field_norm(realize(dc), 10, C, phi))
        modulus = p**j
        error = (s * pow(v, -1, m) - 1) % m
        assert error % modulus == 0
        dc *= 1 + modulus * ((error // modulus) % p) * h
    d = realize(dc)
    assert int(field_norm(d, 10, C, phi)) == s
    u = w * field_inverse(d, C, phi, lambda z: pow(int(z), -1, m)) % phi
    assert int(field_norm(u, 20, C, phi)) == 1
    for i in range(20):
        b, prod = C([0]), C([1])
        for j in range(20):
            b += prod * x.pow_mod(i * pow(2, j, N), phi) % phi
            prod = prod * sig(u, j, C, phi) % phi
        assert prod.is_one()
        if any(int(z) % p for z in b.coeffs()):
            assert b == u * sig(b, 1, C, phi) % phi
            return m, [int(z) for z in dc.coeffs()], [int(z) for z in b.coeffs()]
    raise AssertionError("local Hilbert 90 projector has no unit seed")


def crt_pair(a, b, m, k):
    return a + m * (((b - a) * pow(m, -1, k)) % k)


def crt_polynomial(a, b, m, k):
    return [crt_pair(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0, m, k)
            for i in range(max(len(a), len(b)))]


def square_example():
    m, d0, b0 = local_parameters(*LOCAL[0])
    k, d1, b1 = local_parameters(*LOCAL[1])
    M = m * k
    Q = fmpq_poly
    phi, phi5, psi = Q(F25), Q(F5), Q(PSI)
    a = Q(A)
    d, b = map(Q, [crt_polynomial(d0, d1, m, k), crt_polynomial(b0, b1, m, k)])
    t = (Q([0, 1]) + Q([0, 1])**24) % phi
    d = d(t) % phi
    assert sig(d, 10, Q, phi) == d
    a5 = (a % phi5)(Q([0] * 5 + [1])) % phi
    c = d * b * field_inverse(sig(b, 1, Q, phi) * a5 % phi, Q, phi, lambda z: 1 / z) % phi
    r = (a + phi5 * (c - a) * field_inverse(phi5, Q, phi, lambda z: 1 / z)) % psi
    assert (r - a) % phi5 == 0 and (r - c) % phi == 0
    # Common scalar clearing, while preserving both prescribed coefficients.
    den = int(r.denom())
    scale = den * pow(den, -1, M)
    x = Q([0, 1])
    x_inverse = Q([-1] * (N - 1))
    new = a + x * (((r * scale - a) * x_inverse) % psi)
    assert int(new.denom()) == 1
    out = new.numer()
    true_norm, fake_norm = (int(product_at(fmpz_poly(P), fmpz_poly)) for P in (A, out))
    assert true_norm > 0 and isqrt(true_norm)**2 != true_norm
    assert fake_norm > 0 and isqrt(fake_norm)**2 == fake_norm
    assert out[0] == A[0] and out[N] == A[N] and out.degree() == N
    assert all((out[i] - A[i]) % M == 0 for i in range(N + 1))
    print("n=25, matched modulus:", M, "two fixed coefficients")
    print("actual norm bits:", true_norm.bit_length(), "square mimic norm bits:", fake_norm.bit_length())
    return M, true_norm


def nonsquare_example(M):
    p = 101
    modulus = p * p
    C = fmpz_mod_poly_ctx(modulus)
    z = pow(int(primitive_root(modulus)), p * (p - 1) // N, modulus)
    assert pow(z, N, modulus) == 1 and pow(z, N // 5, p) != 1
    delta = C([pow(N, -1, modulus) * pow(z, -j, modulus) for j in range(N)])
    x, psi = C([0, 1]), C(PSI)
    correction = x * ((1 + (p - 1) * delta - C(A)) * C([-1] * (N - 1)) % psi)
    r = C(A) + correction
    out = fmpz_poly(crt_polynomial(A, [int(c) for c in r.coeffs()], M, modulus))
    # Restore the exact endpoints (CRT representative is not generally A).
    out[0], out[N] = A[0], A[N]
    fake_norm = int(product_at(out, fmpz_poly))
    assert out.degree() == N
    assert all((out[i] - A[i]) % M == 0 for i in range(N + 1))
    assert fake_norm % modulus == p
    print("same jets, non-square mimic: valuation at 101 is 1")


if __name__ == "__main__":
    m, _ = square_example()
    nonsquare_example(m)
