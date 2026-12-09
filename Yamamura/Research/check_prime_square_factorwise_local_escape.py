from math import lcm
from fractions import Fraction
from sympy import Poly, symbols, resultant, cyclotomic_poly

x = symbols('x')


def norm_mod(q, d, p, a):
    n = q*q
    pe = p
    e = 1
    while pe*p <= n:
        pe *= p
        e += 1
    assert e >= a
    mod = p**a
    step = p**(e-a+1)
    m = n//step
    # p^e F_n modulo p^a, with X^step renamed X.
    coeff = []
    for j in range(1, m+1):
        z = Fraction(p**(a-1), j)
        coeff.append(z.numerator*pow(z.denominator, -1, mod) % mod)
    B = Poly(sum(c*x**j for j, c in enumerate(coeff, 1)), x)
    phi = Poly(cyclotomic_poly(d, x), x)
    val = int(resultant(phi, B)) % mod
    L = lcm(*range(1, n+1))
    val = val*pow((L//pe) % mod, phi.degree(), mod) % mod
    return val, m


def hard(q):
    n = q*q
    k = n.bit_length()-1
    return 3*(1 << k) <= 2*n and 4*n < 7*(1 << k)


def main():
    count = 0
    for p in [3, 5, 7]:
        for q in [5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 61, 73]:
            if q == p:
                continue
            pe = p
            while pe*p <= q*q:
                pe *= p
            m = q*q//pe
            M = lcm(p, p-1, *[p**f-1 for f in range(1, m)])
            if q % M != 1:
                continue
            for d in [q, q*q]:
                z, _ = norm_mod(q, d, p, 1)
                assert z == 1, (p, q, d, z)
                count += 1
    print('odd-prime mod-p actual norms:', count)
    assert count == 20

    # Monomial reduction: no unit roots. Nonunit root valuations are >=1/m.
    count = 0
    for p, a in [(2, 2), (2, 3), (3, 2), (5, 2)]:
        for q in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
            if q == p or (q-1) % (p**(a-1)*(p-1)):
                continue
            pe = p
            e = 1
            while pe*p <= q*q:
                pe *= p
                e += 1
            if e < a:
                continue
            m = q*q//p**(e-a+1)
            if m >= 2*p**(a-1) or q < a*m:
                continue
            upper, _ = norm_mod(q, q*q, p, a)
            lower, _ = norm_mod(q, q, p, a)
            assert upper == 1 and lower % p == 1, (q,p,a,m,lower,upper)
            count += 1
    print('higher-precision actual pairs:', count)
    assert count == 18

    count = 0
    for q in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        if not hard(q):
            continue
        for d in [q, q*q]:
            z, _ = norm_mod(q, d, 2, 3)
            assert z == 1, (q,d,z)
            count += 1
    print('hard-quarter dyadic factors:', count)
    assert count == 8


if __name__ == '__main__':
    main()
