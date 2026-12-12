#!/usr/bin/env python3
"""Exact dyadic lifting of the scalar harmonic collision derivative."""
from math import gcd, isqrt, lcm
from time import monotonic
from flint import fmpz, fmpz_mat, fmpz_poly, fmpz_mod_poly_ctx

def cyclic_product(ctx, a, b, n):
    c = [fmpz(int(x)) for x in (ctx(a) * ctx(b)).coeffs()]
    c += [0] * (n - len(c))
    return [c[i] + c[i+n] if i+n < len(c) else c[i] for i in range(n)]

def cyclic_coefficients(n):
    L = lcm(*range(1, n + 1))
    return L, [L + L // n] + [L // i for i in range(1, n)]


def harmonic_lift(n, quiet=True):
    assert n >= 3 and n % 2 == 1
    L, a = cyclic_coefficients(n)
    m = 1 << (n.bit_length()-1)
    A, G = fmpz_poly(a), fmpz_poly([1]*n)
    start=monotonic()
    W = G.resultant(A % G)
    assert W > 0 and W % 2 == 1
    if not quiet: print('norm', n, int(W).bit_length(), monotonic()-start, flush=True)
    bound = (n-1) * (L*(1+n.bit_length()))**(n-2)
    bits = (2*bound).bit_length()
    inv = [int(i==n-m) for i in range(n)]
    k=1
    while k<bits:
        j = min(2*k,bits)
        modulus = fmpz(1)<<j
        ctx = fmpz_mod_poly_ctx(modulus)
        err = cyclic_product(ctx,a,inv,n)
        err = [-x for x in err]; err[0] += 1
        if not quiet: print('step',j,monotonic()-start,flush=True)
        if j == bits:
            coefficient0 = inv[0] + sum(inv[(-i)%n] * err[i] for i in range(n))
            eval1 = sum(inv)*(1+sum(err))
            J = (W*(n*coefficient0-eval1)) % modulus
            if 2*J > modulus: J -= modulus
            assert abs(J) <= bound
            return W,J
        delta=cyclic_product(ctx,inv,err,n)
        inv=[(x+y)%modulus for x,y in zip(inv,delta)]
        k=j
    raise AssertionError('no precision lift')

def direct_pencil(n):
    _, a = cyclic_coefficients(n)
    # Multiplication by -A in the critical power basis. Independent of the lift.
    G = fmpz_poly([1] * n)
    curr = -fmpz_poly(a) % G
    columns = []
    for _ in range(n - 1):
        coefficients = curr.coeffs()
        columns.append(coefficients + [0] * (n - 1 - len(coefficients)))
        curr = (curr * fmpz_poly([0, 1])) % G
    D = fmpz_mat(list(map(list, zip(*columns)))).charpoly()
    return D[0], D[1]


def parts(W, p):
    v = 0
    while W % p == 0:
        v += 1
        W //= p
    return v, int(W % p)


def local_hasse(W, n, p, k):
    """Exact Hasse sign of B_k at odd p by p-integral congruence."""
    v = parts(W, p)[0] + (parts(n, p)[0] if k == 2 else 0)
    modulus = p ** (v + 1)
    _, a = cyclic_coefficients(n)
    weights = (1, -1) if k == 1 else (1, -2, 1)
    h = [sum(c * a[(i-j) % n] for j, c in enumerate(weights)) % modulus
         for i in range(n)]
    B = [[h[(-i-j) % n] for j in range(n-1)] for i in range(n-1)]
    data = []
    depth = 0
    while B:
        dim = len(B)
        pivot = next((i for i in range(dim) if B[i][i] % p), None)
        if pivot is None:
            pair = next(((i, j) for i in range(dim) for j in range(i)
                         if B[i][j] % p), None)
            if pair is None:
                assert depth < v
                depth += 1
                modulus //= p
                B = [[x//p for x in row] for row in B]
                continue
            i, j = pair
            for r in range(dim):
                B[i][r] = (B[i][r] + B[j][r]) % modulus
            for r in range(dim):
                B[r][i] = (B[r][i] + B[r][j]) % modulus
            pivot = i
        B[0], B[pivot] = B[pivot], B[0]
        for row in B:
            row[0], row[pivot] = row[pivot], row[0]
        u = B[0][0]
        data.append((depth, int(pow(u % p, (p-1)//2, p) == p-1)))
        inv = pow(u, -1, modulus)
        for i in range(1, dim):
            c = B[i][0]*inv % modulus
            for j in range(i, dim):
                B[i][j] = B[j][i] = (B[i][j] - c*B[0][j]) % modulus
        B = [row[1:] for row in B[1:]]
    assert sum(e for e, _ in data) == v
    odd = sum(e % 2 for e, _ in data)
    exponent = odd*(odd-1)//2*((p-1)//2) + sum(u*(odd-e % 2) for e,u in data)
    return (-1)**(exponent % 2)


def witness(n, W, J):
    C = gcd(W, J)
    remainder = int(W)
    while (g := gcd(C, remainder)) > 1:
        remainder //= g
    assert isqrt(remainder)**2 != remainder
    print(f"n={n}: collision content {C}; isolated part nonsquare", flush=True)
    return C


if __name__ == "__main__":
    import sys
    if sys.argv[1:]:
        for n in map(int, sys.argv[1:]):
            witness(n, *harmonic_lift(n, False))
    else:
        for n, expected in ((9, 1), (25, 31), (49, 1), (81, 1), (225, 2187),
                            (441, 1), (841, 1)):
            W, J = harmonic_lift(n)
            assert witness(n, W, J) == expected
            if n <= 81:
                assert (W, J) == direct_pencil(n)
            if n == 25:
                assert parts(W, 31) == (2, 15)
                assert (local_hasse(W, n, 31, 2), local_hasse(W, n, 31, 1)) == (1, -1)
            if n == 225:
                assert parts(W, 3) == (8, 1)
                assert (local_hasse(W, n, 3, 2), local_hasse(W, n, 3, 1)) == (1, 1)
        print("four independent full characteristic pencils; two local Hasse controls")
