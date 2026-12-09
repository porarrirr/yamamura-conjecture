"""Exact integer certificates for projected cyclotomic squareclass cuts."""
from math import gcd, lcm, isqrt


def det(a):
    a = [row[:] for row in a]
    prev, sign = 1, 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                v = a[i][j]*a[k][k] - a[i][k]*a[k][j]
                a[i][j], r = divmod(v, prev)
                assert r == 0
            a[i][k] = 0
        prev = a[k][k]
    return sign*a[-1][-1]


def norm(c, d):
    h = d//3
    D = 2*h  # Phi_d = X^(2h)+X^h+1, d in {3,9}
    cols = []
    for i in range(D):
        a = [0]*i + c[:]
        a += [0]*max(0, D-len(a))
        for j in range(len(a)-1, D-1, -1):
            a[j-h] -= a[j]
            a[j-D] -= a[j]
        cols.append(a[:D])
    return det([list(row) for row in zip(*cols)])


def strip(a, b):
    while (g := gcd(a, b)) > 1:
        a //= g
    return a


def chi(a, q):
    v = pow(a % q, (q-1)//2, q)
    return -1 if v == q-1 else v


def prime(q):
    return q > 1 and all(q % j for j in range(2, isqrt(q)+1))


def hard(n):
    t = 1 << (n.bit_length()-1)
    return 3*t <= 2*n and 4*n < 7*t


def main():
    L, c, exceptions = 1, [0]*9, []
    for m in range(1, 1801):
        N = lcm(L, m)
        c = [v*(N//L) for v in c]
        c[(m-1)%9] += N//m
        L = N
        a, b = norm(c, 3), norm(c, 9)
        if m == 9:
            A, B = a, b
            assert (A, B) == (3109591, 98481394090065580021)
        g = strip(gcd(a, b), L)
        if g > 1:
            exceptions.append((m, g))
    print('band exceptions through 1800:', exceptions)
    assert exceptions == [(2,3),(5,19),(10,19)]
    q, n = 19, 3249
    assert prime(q) and n == 9*q*q and hard(n)
    L = lcm(*range(1, n+1))
    c = [L]+[0]*8
    for j in range(1, n+1):
        c[j%9] += L//j
    a, b = norm(c, 3), norm(c, 9)
    assert a > 0 and b > 0 and gcd(a,b) == 1
    assert (chi(a,q), chi(b,q)) == (-1,-1)
    print('n=3249 norm bits, residues, gcd:', a.bit_length(), b.bit_length(), a%q, b%q, gcd(a,b))
    q = 599
    assert prime(q) and hard(9*q*q) and q > 9
    assert (chi(A,q),chi(B,q),chi(3,q),chi(19,q)) == (-1,-1,1,1)
    M = 4*3*19*A*B
    assert gcd(q,M) == 1
    print('family q=599 mod', M, 'PASS')


if __name__ == '__main__':
    main()
