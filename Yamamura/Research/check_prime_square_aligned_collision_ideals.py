from math import gcd, isqrt, lcm
from sympy import Matrix, Poly, cyclotomic_poly, symbols, primitive_root, isprime
from sympy.matrices.normalforms import hermite_normal_form


def split_counts(q, p):
    n = q*q
    assert isprime(q) and isprime(p) and (p-1)%n == 0 and p > n
    z = pow(int(primitive_root(p)), (p-1)//n, p)
    assert pow(z, n, p) == 1 and pow(z, q, p) != 1
    c = [1] + [pow(k, -1, p) for k in range(1, n+1)]
    def val(i):
        t = pow(z, i, p)
        r = 0
        for a in reversed(c):
            r = (r*t+a)%p
        return r
    f = {i: val(i) for i in range(1, n)}
    lower = [i for i in range(1, n) if i%q == 0]
    upper = [i for i in range(1, n) if i%q != 0]
    C = {(i,j) for i in lower for j in upper if f[i] == f[j]}
    R = {(min(i,n-i),min(j,n-j)) for i in lower for j in upper
         if f[i]*f[n-i]%p == f[j]*f[n-j]%p}
    Cr = {(min(i,n-i),min(j,n-j)) for i,j in C}
    Z = {(i,j) for i in lower for j in upper if f[i] == 0 and f[j] == 0}
    assert Z <= C
    assert {(min(i,n-i),min(j,n-j)) for i,j in Z} <= Cr & R
    return len(C), len(R), len(Cr & R), len(Z)


def exact(q):
    n = q*q
    L = lcm(*range(1, n+1))
    x = symbols('x')
    phi = Poly(cyclotomic_poly(n,x),x)
    deg = phi.degree()
    def red(p): return p.rem(phi)
    def mul(a,b): return red(a*b)
    powers = [red(Poly(x**i,x)) for i in range(n)]
    def value(i):
        r = Poly(L,x)
        for k in range(1,n+1):
            r += (L//k)*powers[(k*i)%n]
        return r
    def mat(a):
        return Matrix.hstack(*[
            Matrix([red(a*powers[j]).nth(i) for i in range(deg)])
            for j in range(deg)])
    def absnorm(a): return abs(int(mat(a).det(method='domain-ge')))
    def root_square(a):
        b = isqrt(a)
        assert b*b == a
        return b
    low = Poly(cyclotomic_poly(q,x),x)
    A = Poly(L+sum((L//k)*x**k for k in range(1,n+1)),x)
    U = abs(int(low.resultant(A.rem(low))))
    V = absnorm(value(1))
    J = K = M = 1
    b = value(1)
    bi = value(n-1)
    By = mul(b,bi)
    for a in range(1,(q+1)//2):
        u, ui = value(q*a), value(n-q*a)
        Bx = mul(u,ui)
        d = mul(mul(u-b,u-bi),mul(ui-b,ui-bi))
        e = Bx-By
        md, me = mat(d), mat(e)
        J *= root_square(abs(int(md.det(method='domain-ge'))))
        K *= root_square(abs(int(me.det(method='domain-ge'))))
        H = hermite_normal_form(md.row_join(me))
        M *= root_square(abs(int(H.det(method='domain-ge'))))
    assert gcd(J,K)%M == 0
    def strip(a):
        while a%q == 0:
            a //= q
        return a
    assert strip(M)%strip(gcd(U,V)) == 0
    print('exact', q, 'bits J,K,M', J.bit_length(), K.bit_length(),
          M.bit_length(), 'gcd(U,V)', gcd(U,V))


if __name__ == '__main__':
    for q,p,expected in [(5,601,(1,0,0,0)),(7,491,(1,0,0,0)),
                         (29,33641,(1,1,0,0))]:
        r = split_counts(q,p)
        print(q,p,r)
        assert r == expected
    exact(3)
