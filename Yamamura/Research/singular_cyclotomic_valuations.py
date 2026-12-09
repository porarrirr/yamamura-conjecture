"""Exact p=3 square-class criterion, plus independent small-degree checks."""
from fractions import Fraction
from math import isqrt
import argparse


def vp(n, p):
    assert n
    n = abs(n)
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def harmonic_unit(n, p, e, precision):
    """p^e F_n(1) modulo p^precision, using only p-unit inverses."""
    modulus = p**precision
    s = p**e
    for k in range(1, n + 1):
        b = vp(k, p)
        if e - b < precision:
            s += p**(e-b) * pow(k // p**b, -1, modulus)
    return s % modulus


def local3(n):
    assert n >= 5 and n % 4 == 1
    a = vp(n, 3)
    d = n // 3**a
    e = 0
    while 3**(e+1) <= n:
        e += 1
    digit = n // 3**e
    if digit == 1:
        r_val, r_unit = 0, 1
    else:
        # Largest noninteger threshold e+a-1/2; cap at e+a.
        cap = e + a
        h = harmonic_unit(n, 3, e, cap) if a else 1
        t = vp(h, 3) if h else cap
        r_val = sum(2*3**(j-1)*min(t, e+a-2*j+1) +
                    (3**(j-1) if t >= e+a-2*j+2 else 0)
                    for j in range(1, a+1))
        r_unit = d % 3
    v = a - e*(n-1) + r_val
    unit = d*r_unit % 3
    return v, unit, (v % 2 != 0 or unit == 2)


def direct(n):
    """Independent exact discriminant over Q via SymPy."""
    import sympy as sp
    x = sp.Symbol('x')
    f = sp.Poly(1 + sum(x**k/sp.Integer(k) for k in range(1,n+1)), x)
    disc = Fraction(f.discriminant())
    a, b = vp(disc.numerator,3), vp(disc.denominator,3)
    unit = (disc.numerator//3**a) * pow(disc.denominator//3**b,-1,3) % 3
    return a-b, unit


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', type=int, default=101)
    ap.add_argument('--limit', type=int, default=10001)
    args = ap.parse_args()
    checks = 0
    for n in range(5,args.check+1,4):
        assert local3(n)[:2] == direct(n), (n,local3(n),direct(n))
        checks += 1
    total = new = squares = square_new = 0
    examples = []
    for n in range(5,args.limit+1,4):
        v,u,w = local3(n)
        total += 1
        a = vp(n,3)
        assert n == 21 or v % 2 == a % 2, (n,v,a)
        q = 1
        while 3*q <= n: q *= 3
        singular = n//q == 2 and a > 0
        if isqrt(n)**2 == n: squares += 1
        if w and singular:
            new += 1
            if isqrt(n)**2 == n: square_new += 1
            if len(examples)<12 or isqrt(n)**2 == n: examples.append((n,v,u))
    print(dict(checks=checks, degrees=total, square_degrees=squares,
               singular_witnesses=new, singular_square_witnesses=square_new,
               examples=examples))
    expected = {1:0,2:1,6:0,7:1,8:0,21:0,22:1,23:0,66:0,67:0,68:0}
    for k,v in expected.items():
        h = sum((Fraction(1,i) for i in range(1,k+1)), Fraction())
        assert vp(h.numerator,3)-vp(h.denominator,3) == v
    h = sum((Fraction(1,i) for i in range(1,22)), Fraction())
    assert h.numerator*pow(h.denominator,-1,9)%9 == 5
    assert local3(21) == (-34,1,False)


if __name__ == '__main__':
    main()
