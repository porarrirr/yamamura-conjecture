"""Exact arithmetic controls, not a splitting-field or Lean verification."""
from fractions import Fraction


def vp(x, p):
    assert x != 0
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def scaled_coeffs(n, p, modulus):
    e = 0
    while p ** (e + 1) <= n:
        e += 1
    return e, [p**e] + [p**(e-vp(j,p))*pow(j//p**vp(j,p), -1, modulus) % modulus
                        for j in range(1, n+1)]


def evaluate(coeffs, x, modulus):
    value = 0
    for c in reversed(coeffs):
        value = (value*x+c) % modulus
    return value


def lift_prime_to_p_root(z, order, p, precision):
    m = p
    assert pow(z, order, p) == 1 and order % p
    for _ in range(1, precision):
        error = (pow(z, order, m*p)-1)//m % p
        z += m*(-error*pow(order*pow(z,order-1,p),-1,p) % p)
        m *= p
    assert pow(z,order,m) == 1
    return z


def actual_control():
    # Known #257 hard-quarter example: not new degree coverage.
    n,p = 49,88725463
    M = p**2
    z = lift_prime_to_p_root(63470053,n,p,2)
    e, coeffs = scaled_coeffs(n,p,M)
    assert e == 0 and vp(evaluate(coeffs,z,M),p) == 1
    # K=Q_p(pi), pi^3=p, u=pi gives q=2/3.
    assert Fraction(2,p-2) < Fraction(2,3) < 1


def ramified_synthetic_control():
    # n is a hard-quarter square and p|n, but the constant is intentionally
    # adjusted. This tests the local deformation, NOT the actual F_n at p.
    n,p,h = 441,7,11
    precision = 19
    M = p**precision
    z = lift_prime_to_p_root(2,3,p,precision)
    assert pow(z,n,M)==1 and z%p!=1
    a = vp(n,p)
    e, coeffs = scaled_coeffs(n,p,M)
    coeffs[0] = (coeffs[0] + p**(e+h) - evaluate(coeffs,z,M)) % M
    assert vp(evaluate(coeffs,z,M),p)==e+h
    u = p**3
    c = -n*u*u*pow(2,-1,M) % M
    q = vp(c,p)
    assert q == 8 and q > 3*a+Fraction(2,p-2) and h > q
    beta = u*pow(z,(n+1)//2,M)*(z-1) % M
    assert vp(beta,p) == 3
    A = n*pow(2*z*(z-1),-1,M) % M
    assert (A*beta*beta+c*(z-1)) % M == 0
    # p^e times the deformed polynomial evaluated at z+beta*Y,
    # divided by p^e A beta^2, gives Y^2-1 modulo p.
    coeffs[0]=(coeffs[0]-p**e*c)%M
    coeffs[1]=(coeffs[1]+p**e*c)%M
    scale=p**(e+q)
    unit=(p**e*A*beta*beta % M)//scale % p
    assert unit
    for y in range(p):
        value=evaluate(coeffs,z+beta*y,M)
        assert value%scale==0
        assert value//scale%p == unit*(y*y-1)%p
    return n,p,q


def bounds():
    checks=0
    for p in (3,5,7,11,13,19,31,101):
        delta=Fraction(1,p-2)
        for j in range(3,10001):
            v=vp(j,p)
            assert (j-2)*delta>=v
            for a in (1,2,4,8):
                assert (j-2)*(a+delta-Fraction(1,p-1))>=v
            checks+=5
    return checks


if __name__=='__main__':
    actual_control()
    n,p,q=ramified_synthetic_control()
    print(f'PASS: known actual depth control; synthetic n={n}, p={p}, q={q}; {bounds()} coefficient bounds')
