"""Exact degree-dependent value-modulus certificates; not a coverage search."""
import math
import sympy as sp


def res_mod(f, g, M):
    """Resultant modulo M with unit-leading Euclidean steps; fail otherwise."""
    def trim(h):
        h = [c % M for c in h]
        while h and h[-1] == 0:
            h.pop()
        return h
    f, g = trim(f), trim(g)
    ans = 1
    while g:
        a, b = len(f) - 1, len(g) - 1
        if b == 0:
            return ans * pow(g[0], a, M) % M
        if a < b:
            if a * b % 2:
                ans = -ans
            f, g = g, f
            continue
        if math.gcd(g[-1], M) != 1:
            raise ArithmeticError('nonunit leading coefficient')
        inv = pow(g[-1], -1, M)
        r = f[:]
        while len(r) >= len(g):
            c = r[-1] * inv % M
            k = len(r) - len(g)
            for j, v in enumerate(g):
                r[k + j] = (r[k + j] - c * v) % M
            while r and r[-1] == 0:
                r.pop()
        if not r:
            return 0
        ans = ans * pow(g[-1], a - (len(r) - 1), M) % M
        if a * b % 2:
            ans = -ans
        f, g = g, r
    return 0


def data(n, a):
    L = math.lcm(*range(1, n + 1))
    f = [L] + [L // j for j in range(1, n + 1)]
    b = [0] * n
    b[-1] = f[-1]
    for k in range(n - 2, -1, -1):
        b[k] = f[k + 1] + a * b[k + 1]
    A = f[0] + a * b[0]
    Q = sum(a ** k for k in range(n))
    assert A == sum(c * a ** k for k, c in enumerate(f))
    return L, f, b, A, Q


def certificate(n, a, strip, expected):
    L, f, b, A, Q = data(n, a)
    odd = abs(A) // (abs(A) & -abs(A))
    assert odd % strip == 0
    M = odd // strip
    assert M > 1 and math.gcd(M, L) == 1
    R = res_mod([1] * n, b, M)
    sign = int(sp.jacobi_symbol(Q * R % M, M))
    assert sign == expected
    print(n, a, 'modulus digits', len(str(M)), 'Jacobi', sign, flush=True)
    return M, R


def main():
    x = sp.Symbol('x')
    for n in (9, 25, 49):
        for a in (-1, 1, 2, 3):
            L, f, b, A, Q = data(n, a)
            F = sp.Poly.from_list(f[::-1], x)
            B = sp.Poly.from_list(b[::-1], x)
            G = sp.Poly.from_list([1] * n, x)
            assert F == sp.Poly(A, x) + sp.Poly(x - a, x) * B
            P, R = int(G.resultant(F)), int(G.resultant(B))
            assert (P - Q * R) % abs(A) == 0
            for p in (73, 277, 1427, 20543):
                assert res_mod([1] * n, b, p) == R % p
    for n, p, residue in ((25, 73, 33), (25, 277, 26), (49, 44997761, 14550462)):
        L, f, b, A, Q = data(n, 1)
        assert p > n and A % p == 0
        assert all(p % d for d in range(2, math.isqrt(p) + 1))
        P = res_mod([1] * n, f, p)
        assert P == residue and pow(P, (p - 1) // 2, p) == p - 1
    for args in ((25, 1, 3, 1), (25, -1, 1, -1), (49, 1, 1, -1),
                 (441, 1, 11 * 29, -1), (441, -1, 5, -1),
                 (841, 1, 1, 1), (841, -1, 1, 1), (841, 3, 729, -1)):
        certificate(*args)
    print('PASS: 12 integer resultant congruences, 48 modular controls, 3 explicit primes, 8 Jacobi certificates')


if __name__ == '__main__':
    main()
