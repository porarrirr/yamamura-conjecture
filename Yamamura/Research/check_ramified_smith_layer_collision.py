import math
import sympy as s
from sympy.matrices.normalforms import smith_normal_form, hermite_normal_form
from sympy.polys.domains import ZZ

x = s.symbols("x")

def vp(a, p):
    a = abs(int(a))
    assert a
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k

def mult(n, d):
    L = math.lcm(*range(1, n + 1))
    b = [L] + [L // k for k in range(1, n + 1)]
    P = s.Poly(s.cyclotomic_poly(d, x), x)
    A = s.Poly.from_list(list(reversed([sum(b[i::d]) for i in range(d)])), x).rem(P)
    m = P.degree()
    cols = []
    for i in range(m):
        B = (A * s.Poly(x**i, x)).rem(P)
        cols.append([B.nth(j) for j in range(m)])
    return s.Matrix(cols).T

def profile(M, p):
    D = smith_normal_form(M, domain=ZZ)
    return [vp(D[i, i], p) for i in range(D.rows)]

def layer(v, j):
    return sum(k >= j for k in v)

def test(n, d, e, p):
    A, B = mult(n, d), mult(n, e)
    a, b = profile(A, p), profile(B, p)
    N = s.kronecker_product(A, s.eye(B.rows))
    M = s.kronecker_product(s.eye(A.rows), B)
    H = hermite_normal_form(N.row_join(M), D=abs(int(N.det())), check_rank=True)
    z = vp(H.det(), p)
    assert z == sum(min(i, j) for i in a for j in b)
    E, z0 = 0, n
    while z0 >= p:
        E += 1
        z0 //= p
    m = n // p**E
    h = s.Poly(sum(pow(k, -1, p) * x**k for k in range(1, m + 1)), x, modulus=p)
    for c, v in [(d, a), (e, b)]:
        u, r = c, 0
        while u % p == 0:
            u //= p
            r += 1
        ram = int(s.totient(p**r))
        phi = s.Poly(s.cyclotomic_poly(u, x), x, modulus=p)
        assert layer(v, 1) == ram * s.gcd(phi, h).degree()
        if r and u == 1:
            k = sum(v)
            q, t = divmod(k, ram)
            assert sorted(v) == [q] * (ram - t) + [q + 1] * t
    print(n, d, e, p, a, b, z, flush=True)

if __name__ == "__main__":
    for args in [(21, 3, 7, 3), (63, 3, 9, 3), (99, 3, 9, 19),
                 (225, 3, 5, 3), (225, 3, 5, 5), (441, 3, 7, 3),
                 (441, 3, 7, 7)]:
        test(*args)
