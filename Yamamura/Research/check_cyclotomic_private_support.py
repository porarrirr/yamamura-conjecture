"""Exact private-factor certificate; no prime search or complementary integer resultant."""
from math import gcd, isqrt, lcm
from random import Random


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def rem(a, b, m):
    a = a[:]
    inv = pow(b[-1], -1, m)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] * inv % m
        if c:
            for j in range(len(b) - 1):
                a[i+j] = (a[i+j] - c*b[j]) % m
    return trim(a[:len(b)-1])


def common_support(a, b, m):
    """For initial a monic: largest divisor of m supported on primes dividing Res(a,b)."""
    if m == 1:
        return 1
    a = trim([x % m for x in a])
    b = trim([x % m for x in b])
    while b:
        g = gcd(b[-1], m)
        if g != 1:
            return common_support(a, b, g) * common_support(a, b, m//g)
        a, b = b, rem(a, b, m)
    assert a  # a,b cannot both vanish mod any prime of the initial modulus
    return m if len(a) > 1 else 1


def norm3_case(n):
    assert n % 3 == 0 and n % 2 == 1
    L = lcm(*range(1, n+1))
    F = [L] + [L//k for k in range(1, n+1)]
    c = [sum(F[i::3]) for i in range(3)]
    a, b = c[0]-c[2], c[1]-c[2]
    R = a*a-a*b+b*b
    assert R > 0
    B = [int(i % 3 == 0) for i in range(n-2)]
    T = common_support(B, F, R)
    U = R//T
    assert R % T == 0 and gcd(T, U) == 1
    assert isqrt(U)**2 != U
    print(n, R.bit_length(), R % 8, T, U.bit_length(), U % 8)
    return R, T, U


def independent_controls():
    import sympy as s
    x = s.Symbol('x')
    rng = Random(1729)
    def check(a, b, m):
        r = int(s.resultant(sum(v*x**i for i,v in enumerate(a)),
                            sum(v*x**i for i,v in enumerate(b)), x))
        expect = 1
        for p,e in s.factorint(m).items():
            if r % p == 0:
                expect *= p**e
        assert common_support(a,b,m) == expect
    for _ in range(300):
        a = [rng.randrange(-8,9) for _ in range(rng.randrange(1,7))]+[1]
        b = [rng.randrange(-8,9) for _ in range(rng.randrange(1,7))]
        m = rng.randrange(2,10000)
        check(a,b,m)
    # overlapping modulus split, zero resultant, and ramified repeated factor
    for a,b,m in [([0,1],[6,2],72),([1,1],[2,2],72),([1,2,1],[1,1],125),([0,1],[0],63)]:
        check(a,b,m)
    for n in (9,15,21,27,33,45):
        L=lcm(*range(1,n+1)); F=[L]+[L//k for k in range(1,n+1)]
        B=[int(i%3==0) for i in range(n-2)]
        R=int(s.resultant(x*x+x+1,sum(v*x**i for i,v in enumerate(F)),x))
        check(B,F,R if R<10**12 else 2**4*3**4*5**2*7**3)
    print('310 independent support comparisons passed')


if __name__ == '__main__':
    import sys
    independent_controls()
    print('n norm_bits norm_mod8 shared_part private_bits private_mod8')
    for n in (map(int,sys.argv[1:]) if len(sys.argv)>1 else (81,225,441,729)):
        norm3_case(n)
