"""Exact odd support and cross-packet tests at n=53361."""
from functools import cache
from math import gcd
from flint import fmpz, fmpz_poly
from sympy import cyclotomic_poly, primerange, symbols

N=53361
X=symbols('x')


@cache
def phi(d):
    return list(reversed(list(map(int,cyclotomic_poly(d,X,polys=True).all_coeffs()))))


@cache
def lcm_denominators():
    L=fmpz(1)
    for p in primerange(2,N+1):
        a=p
        while a*p<=N:
            a*=p
        L*=a
    return L


def folded(d):
    L=lcm_denominators()
    c=[fmpz(0)]*d
    c[0]=L
    for j in range(1,N+1):
        c[j%d]+=L//j
    return c


def product_tree(values):
    if not values:
        return fmpz(1)
    while len(values)>1:
        values=[values[j]*values[j+1] if j+1<len(values) else values[j]
                for j in range(0,len(values),2)]
    return values[0]


def auto(A,g,d,C):
    c=[0]*d
    for j,v in enumerate(A.coeffs()):
        c[j*g%d]=v
    return fmpz_poly(c)%C


def saturate(W,B):
    while (g:=W.gcd(B))!=1:
        W//=g
    return W


def chart():
    from mixed_inert_composite_gcd import CompositeCut, Nonunit
    d=33; C=fmpz_poly(phi(d)); A=fmpz_poly(folded(d))%C
    W=C.resultant(A)
    assert W>0 and W%20857==0 and (W//20857)%20857!=0
    low=product_tree([fmpz(p) for p in primerange(2,N+1)])
    assert W.gcd(low)==20857
    raw=W//20857
    assert raw.gcd(low)==1
    Q=raw
    while True:
        T=CompositeCut(Q)
        a=T.R(C.coeffs()); b=T.R(A.coeffs())
        try:
            while b:
                _,r=T.division(a,b)
                a,b=b,r
            assert a.degree()==1
            r=int(-a[0]*T.lift_inv(a.leading_coefficient()))%Q
            break
        except Nonunit as e:
            Q=saturate(Q,e.value)
            assert Q>1
    assert not Q.is_square()
    rho=T.M(r)
    assert int(rho**33)%Q==1
    for j in [3,11]:
        assert Q.gcd(int(rho**j-1))==1
    for P in [A,C]:
        h=T.M(0)
        for a in reversed(P.coeffs()):
            h=h*rho+T.M(a)
        assert int(h)%Q==0
    print('chart high bits / safe bits',raw.bit_length(),Q.bit_length(),flush=True)
    return W,Q,int(r)


if __name__=='__main__':
    from sys import argv
    W,Q,r=chart()
    if '--chart-file' in argv:
        from pathlib import Path
        out=Path(argv[argv.index('--chart-file')+1])
        out.write_text('\n'.join(format(int(v),'x') for v in [W,Q,r])+'\n')
