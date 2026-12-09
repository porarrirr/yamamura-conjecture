from fractions import Fraction
from itertools import combinations
from math import isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def q(a, p):
    return (pow(a, p - 1, p * p) - 1) // p


def F(n, x, p):
    y = 0
    for j in range(n, 0, -1):
        y = (y + pow(j, -1, p)) * x % p
    return (1 + y) % p


def forms(u, v, p):
    return [1 - 3*v, 1 - 6*u, 1 + 2*u - 3*v*pow(2,-1,p),
            1 - 10*u*pow(3,-1,p) + 2*v]


def norm(v, p):
    return (1 - 3*v*pow(2,-1,p) + 3*v*v*pow(4,-1,p)) % p


def order(x, p):
    a, k = x, 1
    while a != 1:
        a = a*x % p
        k += 1
    return k


def check(p):
    assert prime(p) and p % 12 == 7
    n = (p-1)//2
    xs = [4, 9, pow(4,-1,p), pow(9,-1,p)]
    vals = [F(n,x,p) for x in xs]
    assert vals == [x % p for x in forms(q(2,p), q(3,p), p)]
    z = next(z for z in range(2,p) if (z*z+z+1)%p == 0)
    a,b = F(n,z,p), F(n,pow(z,-1,p),p)
    assert a*b%p == norm(q(3,p),p)
    if p>7:
        assert not (a==b==0)
        if a==0 or b==0:
            assert pow(a or b,(p-1)//2,p)==p-1
    if p>43:
        assert vals.count(0)<=2
        if not a*b%p:
            assert vals[0] and vals.count(0)<=1
    return vals,a,b


def main():
    # Exact rational affine-system certificate, independent of modular tests.
    rows = [(0,-3),(-6,0),(2,Fraction(-3,2)),(Fraction(-10,3),2)]
    expected = [Fraction(7,12)]*3+[Fraction(7,27),Fraction(37,27),Fraction(43,3)]
    for ((a,b),(c,d)), want in zip(combinations(rows,2),expected):
        det=a*d-b*c
        assert det
        u,v=Fraction(b-d,det),Fraction(c-a,det)
        assert 1+ a*u+b*v==1+c*u+d*v==0
        assert 1-Fraction(3,2)*v+Fraction(3,4)*v*v==want
        assert sum(1+r*u+s*v==0 for r,s in rows)==2
    ps=[p for p in range(7,1000,12) if prime(p)]
    for p in ps:
        check(p)
    vals,a,b=check(883)
    assert vals==[287,832,750,272] and (a*b)%883==485
    assert [order(x,883) for x in [4,9]]==[441,63]
    vals,a,b=check(112339)
    assert vals==[110605,5016,16185,28908]
    vals,a,b=check(28843)
    assert (a==0)!=(b==0) and vals[0]!=0
    print(f'PASS: 6 rational pair certificates; {len(ps)} small-prime controls; 2 hard-square controls; one singular order-three control')


if __name__ == '__main__':
    main()
