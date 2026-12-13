#!/usr/bin/env python3
"""Exact harmonic controls for the two-quadratic Rédei mask."""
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



def run():
    q, e = 19, 2
    n = 3**e * q*q
    lcm = Z(1)
    for j in range(2,n+1):
        lcm = lcm.lcm(j)
    coeff = [lcm+lcm//n]+[lcm//j for j in range(1,n)]

    def fold(m):
        return [sum(coeff[i::m]) for i in range(m)]

    def drop(poly,d):
        low = poly % P.cyclotomic(d)
        upper = orbit(poly % P.cyclotomic(q*d), 1+d, q*d, q)
        assert upper == upper.deflate(q).inflate(q)
        return low*upper.deflate(q) % P.cyclotomic(d)

    C_element = orbit(drop(P(fold(q*q)),q),2,q,q-1)
    assert C_element.degree()==0
    C=C_element[0]
    coeff3 = fold(9)
    coeff1 = cube_norm(coeff3)
    coeff0 = fold(3)
    u=mul((coeff1[0]-coeff1[2],coeff1[1]-coeff1[2]),
          (coeff0[0]-coeff0[2],coeff0[1]-coeff0[2]),-1,-1)
    h=P(fold(3*q*q))*P(cube_norm(coeff))
    cond=3*q
    a=orbit(drop(h,cond),2,cond,18)
    theta2=(1+P([Z(k).jacobi(cond) for k in range(cond)]))%P.cyclotomic(cond)
    j=next(k for k in range(1,len(theta2)) if theta2[k])
    d=2*a[j]//theta2[j]
    c=a[0]-d*theta2[0]//2
    assert 2*a==2*c+d*theta2
    assert c.gcd(d)==1 and u[0].gcd(u[1])==1
    R,S=norm(u,-1,-1),norm((c,d),1,14)
    assert R.gcd(C)==S.gcd(C)==R.gcd(S)==1
    assert R.gcd(114)==S.gcd(114)==1
    a,b=u
    J=Z(b*(7*b-8*a)).jacobi(R),Z(d*(d-c)).jacobi(S)
    assert J==(-1,1)
    print(n,'coefficient bits',[x.bit_length() for x in u],[c.bit_length(),d.bit_length()],
          'complement bits',C.bit_length(),'Redei',J)
if __name__ == '__main__':
    run()
