#!/usr/bin/env python3
"""Exact harmonic controls for the two-quadratic Rédei mask."""
import argparse
from functools import reduce

from flint import fmpz as Z, fmpz_poly as P

X = P([0, 1])


def cube_norm(coeff):
    a, b, c = (P(coeff[i::3]) for i in range(3))
    w = a**3 + X*b**3 + X**2*c**3 - 3*X*a*b*c
    length = len(coeff)//3
    return [w[i]+w[length+i]+w[2*length+i] for i in range(length)]


def mul(x, y, trace, constant):
    a, b = x
    c, d = y
    return a*c+constant*b*d, a*d+b*c+trace*b*d


def norm(x, trace, constant):
    a, b = x
    return a*a+trace*a*b-constant*b*b


def orbit(w, g, order, count):
    phi = P.cyclotomic(order)

    def shift(v, j):
        a = [0]*order
        for i, t in enumerate(v):
            a[i*j % order] = t
        return P(a) % phi

    def rec(k):
        if k == 1:
            return w
        y = rec(k//2)
        y = y*shift(y, pow(g, k//2, order)) % phi
        if k % 2:
            y = y*shift(w, pow(g, k-1, order)) % phi
        return y

    return rec(count)


def qnorm(w):
    t = orbit(w, 4, 13, 6)
    gauss = P([0]+[Z(j).jacobi(13) for j in range(1, 13)])
    twice_theta = (1+gauss) % P.cyclotomic(13)
    d = 2*t[2]//twice_theta[2]
    c = t[0]-d*twice_theta[0]//2
    assert 2*t == 2*c+d*twice_theta
    return c, d


def strip(w, modulus):
    return w//w.gcd(pow(modulus, w.bit_length(), w))


def run(e):
    n = 3**e*13**2
    lcm = Z(1)
    for j in range(2, n+1):
        lcm = lcm.lcm(j)
    # Fold the constant and the X^n term together modulo X^n-1.
    coeff = [lcm+lcm//n]+[lcm//j for j in range(1, n)]
    print("degree", n, "lcm bits", lcm.bit_length(), flush=True)
    u = Z(1), Z(0)
    pure = [sum(coeff[i::3**e]) for i in range(3**e)]
    norms = []
    for i in range(e, 0, -1):
        f = pure
        for _ in range(i-1):
            f = cube_norm(f)
        term = f[0]-f[2], f[1]-f[2]
        norms.append(norm(term, -1, -1))
        u = mul(u, term, -1, -1)
        pure = [sum(pure[k::3**(i-1)]) for k in range(3**(i-1))]
    # The 3^e lifts of each primitive 13^j root include ALL mixed packets.
    # The Gauss labels on that 13-part agree since (3/13)=+1.
    for _ in range(e):
        coeff = cube_norm(coeff)
    lower = qnorm(P(coeff) % P.cyclotomic(13))
    upper = orbit(P(coeff) % P.cyclotomic(169), 14, 169, 13)
    assert upper == upper.deflate(13).inflate(13)
    v = mul(lower, qnorm(upper.deflate(13)), 1, 3)
    g, h = u[0].gcd(u[1]), v[0].gcd(v[1])
    a, b = (x//g for x in u)
    c, d = (x//h for x in v)
    R, S = norm((a,b), -1, -1), norm((c,d), 1, 3)
    assert R > 0 and S > 0
    R1, S1 = strip(R, 78), strip(S, 78)
    symbols = Z(b*(4*a-3*b)).jacobi(R1), Z(c*d).jacobi(S1)
    endpoint = Z(a+3*b).jacobi(13), Z(c+d).jacobi(3)
    print("coefficient bits", [x.bit_length() for x in u], [x.bit_length() for x in v])
    print("contents", g, h, "pure packet gcd", reduce(Z.gcd, norms))
    print("removed norm parts", R//R1, S//S1, "Redei", symbols, "endpoints", endpoint)
    if e == 2:
        assert (g,h) == (81,1)
        assert symbols == (-1,1) and endpoint == (-1,1)
        assert R1 == R and S1 == S


if __name__ == "__main__":
    p = argparse.ArgumentParser(__doc__)
    p.add_argument("--exponent", type=int, choices=(2,4), default=2)
    run(p.parse_args().exponent)
