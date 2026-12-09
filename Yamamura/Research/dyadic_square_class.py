"""Dyadic formula and independent exact quotient determinant checks."""
from collections import Counter
from math import isqrt


def formula(n):
    assert n >= 9 and n % 4 == 1
    a = 1 << (n.bit_length() - 1)
    b = a // 4
    return n * (3, 7, 1, 5)[(n - a) // b] % 8


def direct(n):
    """n times det(multiplication by a F_n mod G_n), over Z/8."""
    a = 1 << (n.bit_length() - 1)
    c = [0] * n
    c[0] = a % 8
    for k in range(1, n + 1):
        v = k & -k
        c[k % n] = (c[k % n] + a // v * pow(k // v, -1, 8)) % 8
    # Cyclic reduction followed by X^(n-1)=-sum(X^i,i=0..n-2).
    M = [[(c[(i-j) % n] - c[(n-1-j) % n]) % 8
          for j in range(n-1)] for i in range(n-1)]
    d = 1
    for i in range(n-1):
        j = next(j for j in range(i, n-1) if M[j][i] % 2)
        if j != i:
            M[i], M[j] = M[j], M[i]
            d = -d
        p = M[i][i]
        d = d*p % 8
        inv = pow(p, -1, 8)
        for j in range(i+1, n-1):
            v = M[j][i]*inv % 8
            if v:
                for k in range(i+1, n-1):
                    M[j][k] = (M[j][k]-v*M[i][k]) % 8
    return n*d % 8


if __name__ == "__main__":
    for n in range(9, 130, 4):
        assert formula(n) == direct(n), n
    print("31 direct quotient determinant checks passed")
    ns = range(9, 1000002, 4)
    squares = [n for n in ns if isqrt(n)**2 == n]
    print(len(ns), Counter(map(formula, ns)))
    print(len(squares), Counter(map(formula, squares)))
