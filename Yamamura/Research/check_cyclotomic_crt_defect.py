"""Exact small integral CRT / actual harmonic cokernel controls."""
from math import lcm, prod
import sympy as S
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

x = S.Symbol("x")

def smith(M):
    D = smith_normal_form(M, domain=ZZ)
    return [abs(int(D[i, i])) for i in range(D.rows)]

def matrix_of_residues(n, Q):
    cols = []
    r = S.Poly(1, x)
    for _ in range(n-1):
        cols.append([int(r.nth(i)) for i in range(Q.degree())])
        r = (r*S.Poly(x, x)).rem(Q)
    return S.Matrix(cols).T

def mulmat(n, Q):
    L = lcm(*range(1,n+1))
    P = S.Poly(L+sum(L//i*x**i for i in range(1,n+1)), x)
    r = P.rem(Q)
    cols = []
    for _ in range(Q.degree()):
        cols.append([int(r.nth(i)) for i in range(Q.degree())])
        r = (r*S.Poly(x,x)).rem(Q)
    return S.Matrix(cols).T

def vp(v,p):
    a=0
    while v%p==0:
        v//=p
        a+=1
    return a

def alternating(v):
    if len(v)%2:
        v=[1]+v
    return prod(v[1::2])//prod(v[::2])

for n in [3,5,9,15,21,25]:
    qs=[S.Poly(S.cyclotomic_poly(d,x),x) for d in S.divisors(n)[1:]]
    G=S.Poly(sum(x**i for i in range(n)),x)
    crt=S.Matrix.vstack(*(matrix_of_residues(n,Q) for Q in qs))
    t=smith(crt)
    fs=S.factorint(n)
    for p,a in fs.items():
        r=n//p**a
        expected=[a]*(r-1)
        for j in range(1,a):
            expected += [a-j]*(r*int(S.totient(p**j)))
        assert sorted(vp(v,p) for v in t if v%p==0)==sorted(expected)
    assert t[-1]==(n//next(iter(fs)) if len(fs)==1 else n)
    cv=smith(mulmat(n,G))
    dv=[smith(mulmat(n,Q)) for Q in qs]
    M=lcm(*(v[-1] for v in dv))
    N=cv[-1]
    P=prod(cv)
    assert N%M==0 and (t[-1]*M)%N==0
    assert P==prod(prod(v) for v in dv)
    JC=alternating(cv)
    assert N%JC==0 and S.integer_nthroot(P//JC,2)[1]
    print(n,"CRT exponent",t[-1],"N/M",N//M,"PASS")
