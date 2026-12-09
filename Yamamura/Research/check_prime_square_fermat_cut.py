"""Exact arithmetic controls, not a verification of the general proof."""
from math import lcm
from sympy import Poly, cyclotomic_poly, isprime, nextprime, primerange, resultant, symbols

x = symbols('x')

def actual_mod(q, d, modulus):
    n = q*q
    L = lcm(*range(1, n+1))
    c = [0]*d
    c[0] = L % modulus
    for j in range(1, n+1):
        c[j % d] = (c[j % d] + L//j) % modulus
    return int(resultant(cyclotomic_poly(d, x), sum(a*x**j for j, a in enumerate(c)), x)) % modulus

def order(q, p):
    f, a = 1, p % q
    while a != 1:
        f, a = f+1, a*p % q
    return f

def main():
    lower = upper = capacity = nonzero = 0
    for q in primerange(3, 48):
        n = q*q
        u = lcm(*range(1, n+1))//n
        mod = q*q if q == 3 else q**3
        assert actual_mod(q, q, mod) == pow(u*(1+q*q), q-1, mod)
        lower += 1
        nonzero += pow(u, q-1, q*q) != 1
        if q <= 11:
            assert actual_mod(q, n, q**3) == pow(u, q*(q-1), q**3)
            upper += 1
    for q in primerange(7, 350):
        if not isprime((q-1)//2):
            continue
        n = q*q
        for p in primerange(3, n+1):
            if p == q:
                continue
            f = order(q, p)
            if f % 2 == 0 or pow(p, f, n) != 1:
                continue
            t = p
            while t*p <= n:
                t *= p
            m = n//t
            assert 2*f > m-1
            capacity += 1
    # Known hard-square positive control: actual R_5 has valuation one at 11,
    # and the upper actual norm is a unit. Not new finite coverage.
    assert actual_mod(5, 5, 11**2) % 11 == 0
    assert actual_mod(5, 5, 11**2) != 0
    assert actual_mod(5, 25, 11) != 0
    assert pow(11, 4, 25) != 1
    print(f'PASS: {lower} lower and {upper} upper norm congruences; {nonzero} nonzero lcm quotients; {capacity} safe-root capacity controls; one actual private valuation.')

if __name__ == '__main__':
    main()
