"""Exact controls of the forced two-label Jacobi sign. Standard library."""
from math import gcd, lcm


def resultant(n, coeffs):
    # Multiplication by A in Z[X]/(1+...+X^(n-1)), basis through X^(n-2).
    d = n-1
    a = [coeffs[0]+coeffs[n], *coeffs[1:n]]
    t = [[a[(i-j) % n]-a[(d-j) % n] for j in range(d)] for i in range(d)]
    prev = 1
    for k in range(d-1):
        pivot = t[k][k]
        assert pivot
        for i in range(k+1, d):
            for j in range(k+1, d):
                t[i][j], r = divmod(pivot*t[i][j]-t[i][k]*t[k][j], prev)
                assert r == 0
        prev = pivot
    return t[-1][-1]


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    sign = 1
    while a:
        low = (a & -a).bit_length()-1
        a >>= low
        if low % 2 and n % 8 in (3, 5):
            sign *= -1
        if a % 4 == n % 4 == 3:
            sign *= -1
        a, n = n % a, a
    return sign if n == 1 else 0


def check(n):
    L = lcm(*range(1, n+1))
    M = 1 << (n.bit_length()-1)
    assert 6*M <= 4*n < 7*M and L % M == 0
    coeffs = [L]+[L//j for j in range(1, n+1)]
    R = resultant(n, coeffs)
    assert R > 0 and R % 2
    a = R*(L//M)
    z = -2*a
    N, rem = divmod(z**n-1, z-1)
    assert rem == 0 and gcd(N, R*L) == 1
    signs = []
    for h in [M//2, 2*M]:
        t = pow(z, pow(h, -1, n), N)
        value = 0
        for c in reversed(coeffs):
            value = (value*t+c) % N
        signs.append(jacobi(value, N))
    assert signs[0]*signs[1] == -1
    print(n, R.bit_length(), N.bit_length(), signs)
    q = 5 if n == 25 else 7
    assert n == q*q
    for d, ks in ((q, [1, 2]), (n, [1, q+1])):
        Q = (z**d-1)//(z**(d//q)-1)
        tested = []
        for k in ks:
            t = pow(z, pow((M//2)*k, -1, d), Q)
            value = 0
            for c in reversed(coeffs):
                value = (value*t+c) % Q
            parity = sum(gcd(d, j) == d//q for j in [k-1, k+1])
            parity += ((L//M-1)//2)*(d == q)
            symbol = jacobi(value, Q)
            assert symbol == (-1)**(parity % 2)
            tested.append(symbol)
        assert tested[0]*tested[1] == -1
        print("  d, k, signs", d, ks, tested)


if __name__ == "__main__":
    for degree in (25, 49):
        check(degree)
