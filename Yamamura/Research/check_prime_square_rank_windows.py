from math import gcd, isqrt
from sympy import Poly, cyclotomic_poly, symbols, primerange

x = symbols('x')


def signs(q, p):
    a = (pow(2, q, p) + 1) % p
    b = (pow(2, q*q, p) + 1) % p
    assert a*b % p
    u = a*pow(3, -1, p) % p
    v = b*pow(a, -1, p) % p
    return (u, v, pow(u, (p-1)//2, p), pow(v, (p-1)//2, p))


def leading(n, p):
    t = p
    while t*p <= n:
        t *= p
    return t


def actual_scaled_norm(q, p, d):
    n = q*q
    t = leading(n, p)
    assert 2*t <= n < 3*t
    # Construct p^e F_n mod p coefficientwise.
    c = []
    for i in range(1, n+1):
        j = i
        while j % p == 0:
            j //= p
        c.append(pow(j, -1, p) if i//j == t else 0)
    A = Poly.from_list(list(reversed([0]+c)), x, modulus=p)
    C = Poly(cyclotomic_poly(d, x), x, modulus=p)
    return int(C.resultant(A)) % p


def main():
    assert gcd(113, 936) == 1 and 936 % 72 == 936 % 78 == 0
    assert signs(113, 73) == (11, 57, 72, 1)
    assert signs(113, 79) == (2, 34, 1, 78)
    for p in (73, 79):
        assert 2*101*p*p < 100*113**2
        assert 100*119**2 < 3*99*p*p
        assert all(p % d for d in range(2, isqrt(p)+1))
    assert 3*8192 < 2*113**2 and 4*119**2 < 7*8192
    # Exact integer verification of a nonzero recurrent index.
    j, a, b = 13011, 2102, 2064
    for p, h in ((73, a), (79, b)):
        assert 99*2**j < 100*p**h < 101*2**j
    controls = 0
    for q in primerange(3, 32):
        n = q*q
        for p in primerange(5, n+1):
            if p == q:
                continue
            t = leading(n, p)
            if not 2*t <= n < 3*t:
                continue
            for d in (q, n):
                expected = int(cyclotomic_poly(d, x).subs(x, -2)) % p
                expected = expected*pow(pow(2, -1, p), d-d//q, p) % p
                assert actual_scaled_norm(q, p, d) == expected, (q, p, d)
                controls += 1
    print('PASS: diagonal character rows, all window inequalities, exact j=13011 return,',
          controls, 'independent small finite-field resultants')


if __name__ == '__main__':
    main()
