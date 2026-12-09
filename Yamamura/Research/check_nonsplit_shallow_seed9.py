#!/usr/bin/env python3
"""Two exact computations of the degree-9 harmonic seed resultant."""
from fractions import Fraction
from math import lcm


def determinant_bareiss(rows):
    a = [row[:] for row in rows]
    prev, sign = 1, 1
    for k in range(len(a) - 1):
        i = next(i for i in range(k, len(a)) if a[i][k])
        if i != k:
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                n = a[i][j] * pivot - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(n, prev)
                assert remainder == 0
            a[i][k] = 0
        prev = pivot
    return sign * a[-1][-1]


def remainder(a, b):
    a = list(a)
    while a and len(a) >= len(b):
        k, q = len(a) - len(b), a[-1] / b[-1]
        for j, coeff in enumerate(b):
            a[k+j] -= q * coeff
        while a and not a[-1]:
            a.pop()
    return a


def resultant(a, b):
    m, n = len(a) - 1, len(b) - 1
    if n == 0:
        return b[0]**m
    r = remainder(a, b)
    if not r:
        return Fraction(0)
    return (-1)**(m*n) * b[-1]**(m-len(r)+1) * resultant(b, r)


def red(a, p):
    return a.numerator * pow(a.denominator, -1, p) % p


if __name__ == "__main__":
    m, p = 9, 11
    L = lcm(*range(1, m + 1))
    # First reduce X^m=1, then eliminate X^(m-1) by the geometric relation.
    a = [L // m] + [L // i for i in range(1, m)]
    mat = [[a[(i-j) % m] - a[(m-1-j) % m] for j in range(m-1)]
           for i in range(m-1)]
    value = Fraction(determinant_bareiss(mat), L**(m-1))
    h = [Fraction(0)] + [Fraction(1, j) for j in range(1, m+1)]
    assert value == resultant([Fraction(1)]*m, h)
    assert value == Fraction(306236856729921117043081411, 1626313721561225625600000000)
    assert sum(h) == Fraction(7129, 2520)
    assert red(sum(h), p) == 1 and red(value, p) == 10
    assert red(m*value, p) == 2
    assert pow(red(m*value, p), (p-1)//2, p) == p-1
    assert [pow(p, j, m) for j in range(1, 7)] == [2, 4, 8, 7, 5, 1]
    n = m*p**10
    assert n == 233436821409 == 483153**2 > 6001**2
    assert 6*2**37 <= 4*n < 7*2**37
    print(f"exact seed {value}; residues (1, 10, 2), nonsplit order 6; hard degree {n}")
