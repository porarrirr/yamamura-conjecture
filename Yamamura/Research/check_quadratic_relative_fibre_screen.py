#!/usr/bin/env python3
"""Exact quadratic-relative inversion screen at n=237^2 (requires FLINT)."""
from math import gcd
from time import perf_counter
from flint import fmpz, fmpz_poly
from sympy import primerange


def lcm_prefix(n):
    L=fmpz(1)
    for p in primerange(2,n+1):
        pp=int(p)
        e=pp
        while e*pp<=n:
            e*=pp
        L*=e
    return L


def row_arrays(n,q,m):
    L=lcm_prefix(n)
    cs=[[fmpz(0)]*q for _ in range(m)]
    cs[0][0]=L
    for j in range(1,n+1):
        cs[j%m][j%q]+=L//j
    return list(map(fmpz_poly,cs))


def odd_form(rows):
    assert len(rows)==9
    d1,d2,d3,d4=(rows[j]-rows[-j] for j in range(1,5))
    return d1-d3-d4,d2+d4,d3


def norm_cubic(a,b,c,phi):
    # Multiplication by a+bU+cU² in the basis 1,U,U², U³=3U-1.
    x=[[a,-c,-b],[b,a+3*c,3*b-c],[c,b,a+3*c]]
    m=lambda z: z%phi
    return m(x[0][0]*m(x[1][1]*x[2][2]-x[1][2]*x[2][1])
             - x[0][1]*m(x[1][0]*x[2][2]-x[1][2]*x[2][0])
             + x[0][2]*m(x[1][0]*x[2][1]-x[1][1]*x[2][0]))


def small_controls():
    import random
    rng=random.Random(712)
    rows=[rng.randrange(100) for _ in range(9)]
    A,B,C=odd_form(rows)
    rel=fmpz_poly([1,0,0,1,0,0,1])
    t=fmpz_poly([0,1])
    u=(t+t**8)%rel
    a=fmpz_poly(rows)
    refl=fmpz_poly([rows[0],*rows[:0:-1]])
    assert (a-refl)%rel == ((t-t**8)*(A+B*u+C*u*u))%rel
    for p in (17,19,53,71,73,89):
        for _ in range(40):
            a,b,c=[rng.randrange(p) for _ in range(3)]
            r=fmpz_poly([1,-3,0,1]).resultant(fmpz_poly([a,b,c]))
            dim=norm_cubic(*(fmpz_poly([v]) for v in (a,b,c)),fmpz_poly([1,1]))[0]
            assert (r-dim)%p==0
    print("nine-row inverse identity and 240 direct cubic determinant comparisons pass",flush=True)


def anchor():
    n,q=237**2,79
    timing=perf_counter()
    rows=row_arrays(n,q,9)
    phi=fmpz_poly([1]*q)
    W=phi.resultant(sum(rows,fmpz_poly()))
    assert W.bit_length()==6318863
    print("W79",W.bit_length(),round(perf_counter()-timing,3),flush=True)
    timing=perf_counter()
    a,b,c=(v%phi for v in odd_form(rows))
    # primitive compression may be used only after accounting for its content.
    raw=norm_cubic(a,b,c,phi)
    content=raw.content()
    primitive=fmpz_poly([v//content for v in raw])
    cg=gcd(W,content)
    print("odd content",content.bit_length(),"content gcd",cg,
          "primitive coefficients",max(abs(i).bit_length() for i in primitive),
          "norm construction",round(perf_counter()-timing,3),flush=True)
    timing=perf_counter()
    R=phi.resultant(primitive)
    g=gcd(W,R)
    print("primitive screen",R.bit_length(),"gcd",g,
          "time",round(perf_counter()-timing,3),flush=True)
    return cg,g


if __name__=="__main__":
    import sys
    small_controls()
    if sys.argv[1:]==["--anchor"]:
        print("complete odd screen gcd components",anchor(),flush=True)
