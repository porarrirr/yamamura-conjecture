#!/usr/bin/env python3
"""Require python-flint. Exact three-contact and Hilbert-reciprocity checks."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from random import Random

from flint import nmod_poly


def leg(a, p):
    z = pow(int(a) % p, (p - 1) // 2, p)
    return -1 if z == p - 1 else z


def vunit(x, p):
    a, b = x.numerator, x.denominator
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v, a * pow(b, -1, p) % p


def jac(a, m):
    assert m > 0 and m % 2 == 1
    a %= m
    t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                t = -t
        a, m = m, a
        if a % 4 == m % 4 == 3:
            t = -t
        a %= m
    return t if m == 1 else 0


def hodd(x, y, p):
    a, u = vunit(x, p)
    b, v = vunit(y, p)
    return leg((-1)**(a*b % 2) * pow(u, b, p) * pow(v, a, p), p)


def reciprocity_checks():
    rng = Random(802)
    from math import prod
    for count in (3, 4, 5, 7):
        for _ in range(128):
            ps = rng.sample([3, 5, 7, 11, 13, 17, 19, 23], 3)
            ds = []
            for p in ps:
                d = sorted(rng.sample(range(1, 3*count+1), count))
                if sum(d) % 2:
                    d[-1] += 1
                ds.append(d)
            D = [prod(p**d[i] for p, d in zip(ps, ds)) for i in range(count)]
            eta = []
            for _ in D:
                a = rng.choice([k for k in range(-95, 100) if gcd(k, prod(ps)) == 1])
                b = rng.choice([k for k in range(1, 100) if gcd(k, prod(ps)) == 1])
                eta.append(Fraction(a, b))
            X = [q*r for q, r in zip(D, eta)]
            lhs = prod(hodd(a, b, p) for p in ps for a, b in combinations(X, 2))
            rhs = prod((-1)**(((a-1)*(b-1)//4) % 2) for a, b in combinations(D, 2))
            rhs *= prod(jac(q.numerator, m)*jac(q.denominator, m)
                        for q, m in zip(eta, D))
            assert lhs == rhs
    print("512 synthetic exact strict-depth reciprocity checks")


def leading(n, p):
    pe = 1
    while pe*p <= n:
        pe *= p
    b = n//pe
    h = nmod_poly([0] + [pow(j, -1, p) for j in range(1, b+1)], p)
    x = nmod_poly([0, 1], p)
    g = h.gcd(x.pow_mod(n, h) - 1)
    if g(1) == 0:
        g, rem = divmod(g, x - 1)
        assert not rem
    return pe, h, g


def fold_at(n, p, r, k):
    pe = leading(n, p)[0]
    assert pe >= p**(k-1)
    mod = p**k
    teich = pow(r, p**(k-1), mod)
    assert pow(teich, p-1, mod) == 1
    step = pe//p**(k-1)
    z = pow(teich, step, mod)
    a = 0
    for j in range(n//step, 0, -1):
        x, v = j, 0
        while x % p == 0:
            x //= p
            v += 1
        a = (a*z + p**(k-1-v)*pow(x, -1, mod)) % mod
    return (a*z + pe) % mod


def anchor(s, p, roots, digits, regular, expected, need_q3=True):
    n = s*s
    m = 1 << (n.bit_length()-1)
    assert s % 2 and s % p
    if need_q3:
        assert 6*m < 4*n < 7*m
    pe, h, g = leading(n, p)
    x = nmod_poly([0, 1], p)
    from math import prod
    assert g == prod(x-r for r in roots)
    vals = [vunit(fold_at(n, p, r, 3), p) for r in roots]
    assert vals == list(zip((2,1,1), digits))
    lc = int(h.leading_coefficient())
    mon = h * pow(lc, -1, p)
    hh, rem = divmod(x.pow_mod(n, (x-1)*g*mon)-1, (x-1)*g)
    assert not rem
    R = ((-1)**((n-4)*(n//pe) % 2)*pow(lc,n-4,p)*int(mon.resultant(hh))) % p
    assert R == regular
    assert leg(R*prod(digits), p) == 1
    first = leg(-R*digits[0], p)
    second = first * leg((1-roots[1])*(1-roots[2]), p)
    assert (first, second) == expected
    print(f"n={n}, p={p}: depth (2,1,1), locally square, signs {(first, second)}")


if __name__ == "__main__":
    reciprocity_checks()
    anchor(2669695, 71, (6,25,50), (3,46,22), 24, (-1,-1))
    anchor(348232845, 103, (58,59,72), (24,25,76), 71, (-1,1))

    n0 = 348232845**2
    p = 103
    assert vunit(fold_at(n0, 11, 9, 2), 11)[0] == 1
    assert leading(n0, 11)[2] == nmod_poly([-9, 1], 11)
    print("Independent nonsquare at p=11 for the (-,+) anchor: valuation one")
    from math import lcm
    M = lcm(p-1, p**2-1, p**3-1)
    delta = M * (348232845 * pow(M, -1, p) % p)
    facs = leading(n0, p)[1].factor()[1]
    assert sorted((f.degree(), e) for f, e in facs) == [
        (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1)]
    q3_count = 0
    for t in range(6, 181, 6):
        s = 348232845*p**t + delta
        n = s*s
        m = 1 << (n.bit_length()-1)
        q3 = 6*m < 4*n < 7*m
        if q3:
            anchor(s, p, (58,59,72), (24,25,76), 71, (-1,1))
            q3_count += 1
    assert q3_count >= 2
    print(f"Exact checks at {q3_count} strict-Q3 tower indices t <= 180")
