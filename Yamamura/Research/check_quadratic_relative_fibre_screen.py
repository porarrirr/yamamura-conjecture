#!/usr/bin/env python3
"""Exact quadratic-relative inversion screen at n=237^2 (requires FLINT)."""
from math import gcd
from time import perf_counter
from flint import fmpz, fmpz_poly, fmpz_mod_ctx, fmpz_mod_poly_ctx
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


def row_arrays(n,q,m,L=None):
    if L is None:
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


def trace_numerators(n,q,L,A,W):
    """Recover W Tr(1/A) and W Tr(X/A) by the same inverse lift."""
    bound = (q-1)*(L*(1+n.bit_length()))**(q-2)
    target = (2*bound).bit_length()
    B = [0]*q
    B[-(1<<(n.bit_length()-1))%q] = 1
    k = 1
    while k < target:
        k = min(2*k,target)
        ctx = fmpz_mod_poly_ctx(fmpz(1)<<k)
        X = ctx([0,1])
        rel = X**q-1
        old = ctx(B)
        error = 1-ctx(A).mul_mod(old,rel)
        if k == target:
            def trace_numerator(j):
                coefficient = int(old[j]+sum(old[(j-i)%q]*error[i] for i in range(q)))
                total = int(old(1)*(1+error(1)))
                z = (W*fmpz(q*coefficient-total)) % (fmpz(1)<<k)
                if z >= fmpz(1)<<(k-1):
                    z -= fmpz(1)<<k
                assert abs(z) <= bound
                return fmpz(z)
            return trace_numerator(0),trace_numerator(q-1)
        B = [int(c) for c in old+old.mul_mod(error,rel)]
    raise AssertionError("missing final precision")


def chirp_gcd(n,q,L,A,W,raw):
    # The inverse-lift root coordinate and chirp evaluation are from #711;
    # here the evaluated input is the cubic norm of the odd row form.
    J,JX=trace_numerators(n,q,L,list(A),W)
    assert fmpz(J).gcd(W)==1
    residue=fmpz_mod_ctx(W)
    R=residue(JX)/residue(J)
    assert R**q==1 and R!=1
    assert fmpz(1-int(R)).gcd(W)==1
    ctx=fmpz_mod_poly_ctx(W)
    X=ctx([0,1])
    half=pow(2,-1,q)
    powers=[residue(1)]
    for _ in range(1,q):
        powers.append(powers[-1]*R)
    chirp=ctx([int(powers[-half*k*k%q]) for k in range(q)])
    adj=ctx([int(residue(b)*powers[half*j*j%q]) for j,b in enumerate(raw)])
    conv=adj.mul_mod(chirp,X**q-1)
    vals=[residue(int(conv[i]))*powers[half*i*i%q] for i in range(q)]
    for i in (1,36):
        expect=residue(0)
        for b in reversed(list(raw)):
            expect=expect*powers[i]+b
        assert expect==vals[i]
    prod=residue(1)
    for v in vals[1:]:
        prod*=v
    return W.gcd(fmpz(int(prod)))


def anchor(slow=False):
    n,q=237**2,79
    timing=perf_counter()
    L=lcm_prefix(n)
    rows=row_arrays(n,q,9,L)
    phi=fmpz_poly([1]*q)
    A=sum(rows,fmpz_poly())
    W=phi.resultant(A)
    assert W.bit_length()==6318863
    print("W79",W.bit_length(),round(perf_counter()-timing,3),flush=True)
    timing=perf_counter()
    a,b,c=(v%phi for v in odd_form(rows))
    raw=norm_cubic(a,b,c,phi)
    if not slow:
        g=chirp_gcd(n,q,L,A,W,raw)
        print('odd screen whole gcd',g,'time after W',
              round(perf_counter()-timing,3),flush=True)
        assert g==1
        return g
    # Primitive compression may be used only after accounting for its content.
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
        anchor()
    elif sys.argv[1:]==["--anchor-slow"]:
        print("complete odd screen gcd components",anchor(slow=True),flush=True)
