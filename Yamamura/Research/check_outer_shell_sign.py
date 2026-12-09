"""Exact arithmetic controls for outer-shell squareclasses (not p-adic factorization)."""
from math import comb
import sympy as sp


def unit_class(value, p):
    assert value
    k = 0
    while value % p == 0:
        value //= p
        k += 1
    return k, pow(int(value) % p, (p-1)//2, p)


def depth(n, p, a):
    e, P = 0, 1
    while P*p <= n:
        e, P = e+1, P*p
    M = p**(e+5)
    z = pow(a, p**(e+4), M)
    assert pow(z, n, M) == 1 and z % p == a
    v, power = P, 1
    for j in range(1, n+1):
        power = power*z % M
        u, h = j, 0
        while u % p == 0:
            u, h = u//p, h+1
        v = (v + power*p**(e-h)*pow(u, -1, M)) % M
    k = 0
    assert v
    while v % p == 0:
        v, k = v//p, k+1
    # G_n(z+T)*(z-1+T)=(z+T)^n-1; compute needed coefficients.
    prev, gs = 0, []
    for j in range(p**(e-1)):
        prev = (comb(n, j)*pow(a, n-j, p)-(j == 0)-prev)*pow(a-1, -1, p) % p
        if j+1 in {p**r for r in range(1, e)}:
            gs.append(prev)
    return e, n//P, k, v % p, gs


def main():
    x = sp.Symbol('x')
    for p, r in [(5, 1), (7, 1), (11, 1), (5, 2)]:
        d = p**r*(p-1)
        j = d-p**r+2
        # Eisenstein model with the same dominant derivative exponent as an outer shell.
        P = x**d+p**r*x**j+p
        k, chi = unit_class(sp.discriminant(P, x), p)
        assert k == d*(r+1)-(p**r-1)
        assert chi == pow((-1)**((p-1)//2) % p, (p-1)//2, p)
        print('synthetic outer', p, r, k, chi)
    for p in [5, 7, 11, 13, 17, 19]:
        d = p-2
        k, chi = unit_class(sp.discriminant(x**d+p, x), p)
        assert k == p-3
        assert chi == pow((2*(-1)**((p-1)//2)) % p, (p-1)//2, p)
    for n, a, expected in [(245, 9, (2, 2, 2, 8, [10])),
                            (3005, 9, (3, 2, 4, 9, [3, 6])),
                            (13225, 3, (3, 9, 1, 5, [4, 7])),
                            (13225, 9, (3, 9, 2, 2, [10, 6]))]:
        got = depth(n, 11, a)
        assert got == expected, (n, a, got)
        print('actual critical data', n, a, got)
    n, p = 13225, 11
    H = sp.Poly(sum(pow(j, -1, p)*x**j for j in range(1, 10)), x, modulus=p)
    u, v, N = sp.Poly(x, x, modulus=p), sp.Poly(1, x, modulus=p), n
    while N:
        if N % 2:
            v = (v*u) % H
        u, N = (u*u) % H, N//2
    assert H.gcd(v-1) == sp.Poly((x-3)*(x-9), x, modulus=p)
    assert 3*2**13 <= 2*n < 7*2**12
    # Only singular depths 1 and 2, so the global inertia sign is odd.
    assert (1+2) % 2 == 1
    print('PASS: shell models, critical data, complete singular gcd at (13225,11)')


if __name__ == '__main__':
    main()
