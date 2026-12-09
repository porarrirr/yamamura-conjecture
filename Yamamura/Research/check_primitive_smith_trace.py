#!/usr/bin/env python3
"""Exact primitive trace module: maximal-order Smith depths and witness tests."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt,lcm,prod
from time import monotonic

from flint import fmpq_poly,fmpz_mat,fmpz_poly
from sympy import divisors, primitive_root

X=fmpz_poly([0,1])
ONE=fmpz_poly([1])


def vp(z,p):
    assert z
    r=0
    while z%p==0:
        z//=p
        r+=1
    return r


def traces(r):
    T=[fmpz_poly([2]),X]
    for _ in range(1,r):
        T.append(X*T[-1]-T[-2])
    return T[:r+1]


def jets(a):
    m=len(a)//2
    w=a+[0]
    T=traces(m)
    P=fmpz_poly([2*w[m]])
    D=fmpz_poly()
    U0,U1=fmpz_poly(),ONE
    for k in range(1,m+1):
        P+=(w[m-k]+w[m+k])*T[k]
        D+=(w[m-k]-w[m+k])*U1
        U0,U1=U1,X*U1-U0
    return P**2, (X**2-4)*D**2, ONE+sum(T[1:m],fmpz_poly())


def cyclotomic_trace_polys(n):
    cyclo={1:X-1}
    for d in divisors(n)[1:]:
        poly=X**d-1
        for c,q in cyclo.items():
            if d%c==0:
                poly,r=divmod(poly,q)
                assert not r
        cyclo[d]=poly
        m=poly.degree()//2
        t=traces(m)
        yield d, fmpz_poly([poly[m]])+sum((poly[m+j]*t[j] for j in range(1,m+1)),fmpz_poly())


def mulrows(a,q):
    """Rows are the coordinates of multiplication on the successive basis powers."""
    N=q.degree()
    a=a%q
    for _ in range(N):
        yield [a[j] for j in range(N)]
        a=(X*a)%q


def trace_smith(U,V,q):
    N=q.degree()
    h=U-V
    ideal=fmpz_mat(list(mulrows(U,q))+list(mulrows(V,q))).hnf()
    L=fmpz_mat([[ideal[i,j] for j in range(N)] for i in range(N)])
    assert L.det()>0
    H=fmpz_mat(list(mulrows(h,q)))
    S=L.transpose().solve(H.transpose())
    assert all(S[i,j].denominator==1 for i in range(N) for j in range(N))
    M=fmpz_mat([[int(S[i,j]) for j in range(N)] for i in range(N)]).snf()
    assert abs(int(H.det()))==int(L.det())*prod(int(M[i,i]) for i in range(N))
    assert abs(int(q.resultant(h)))==abs(int(H.det()))
    return [int(M[i,i]) for i in range(N)],int(L.det())


def combine_invariant_factors(blocks):
    # Sort valuations simultaneously by a gcd/lcm insertion network.
    # A compare/exchange in each valuation is exactly gcd/lcm globally.
    factors=[]
    for ds in blocks:
        for v in ds:
            factors.append(v)
            for j in range(len(factors)-1,0,-1):
                a,b=factors[j-1:j+1]
                if b%a==0:
                    break
                g=gcd(a,b)
                factors[j-1:j+1]=[g,a//g*b]
    assert all(b%a==0 for a,b in zip(factors,factors[1:]))
    return factors


def from_roots(n,p,depths):
    # Interpolate marked sectors, with actual mod-8 coefficient jets unchanged.
    a=actual(n)
    digits=1+max(depths)
    modulus=p**digits
    z=pow(int(primitive_root(p)),p**(digits-1)*(p-1)//n,modulus)
    xs=[pow(z,j,modulus) for j in range(n)]
    assert pow(z,n,modulus)==1 and len(set(xs))==n
    values=[1]*n
    for j,k in zip((1,3),depths):
        values[j]=p**k
    exact=a[:n]
    exact[0]+=a[-1]
    for i in range(n):
        v=pow(n,-1,modulus)*sum(t*pow(x,-i,modulus) for t,x in zip(values,xs))
        a[i]+=8*((v-exact[i])*pow(8,-1,modulus)%modulus)
    assert [int(fmpz_poly(a)(x))%modulus for x in xs]==values
    return a


def actual(n):
    L=lcm(*range(1,n+1))
    return [L]+[L//i for i in range(1,n+1)]


def interpolate(values):
    out=[Fraction(0)]*len(values)
    basis=[Fraction(1)]
    while values:
        for i,b in enumerate(basis):
            out[i]+=values[0]*b
        d=len(basis)
        basis=[Fraction(0)]+[b/d for b in basis]
        for i in range(d):
            basis[i]-=(d-1)*basis[i+1]
        values=[b-a for a,b in zip(values,values[1:])]
    assert all(z.denominator==1 for z in out)
    return fmpz_poly([z.numerator for z in out])


def ratio_mod(num,den,q):
    q=fmpq_poly(q)
    num=fmpq_poly(num)%q
    den=fmpq_poly(den)%q
    g,inverse,_=den.xgcd(q)
    assert g==1
    r=num*inverse%q
    assert (r*den)%q==num
    return r


def log_derivative(a):
    n=len(a)-1
    phi=fmpz_poly([1]*n)
    rho=ratio_mod(fmpz_poly([0]+list(reversed(a))),fmpz_poly(a),phi)
    return (n-1+n*rho[0]-rho(1))/4


def raw_singletons(a, use_annihilator=False):
    # Strip every prime where content or geometric collision could contribute.
    # No matrix reduction, target resultant factorization, or content recovery.
    n=len(a)-1
    A=fmpz_poly(a)
    raw=2**(n-1)*int(fmpz_poly([1]*n).resultant(A))
    if use_annihilator:
        U,V,_=jets(a)
        den=lcm(*(int(ratio_mod(U,U-V,q).denom())
                  for _,q in cyclotomic_trace_polys(n)))
    else:
        den=int(log_derivative(a).denominator)
    assert raw>0 and raw%den==0
    return remove_support(raw,2*n*(raw//den)), raw


def minor_denominator_2(U,V,orders):
    """Independently recover d_N*d_(N-1) from size <=2 rational minors."""
    N=sum(q.degree() for _,q in orders)
    cols=[[0]*N for _ in range(N)]
    offset=0
    for _,q in orders:
        r=ratio_mod(U,U-V,q)
        for j in range(q.degree()):
            for i in range(q.degree()):
                cols[offset+j][offset+i]=r[i]
            r=(r*fmpq_poly(X))%fmpq_poly(q)
        offset+=q.degree()
    first=lcm(*(int(getattr(a,"denominator",1)) for c in cols for a in c))
    second=first
    pairs=list(combinations(range(N),2))
    for i,j in pairs:
        v,w=cols[i],cols[j]
        for k,l in pairs:
            det=v[k]*w[l]-v[l]*w[k]
            second=lcm(second,int(getattr(det,"denominator",1)))
    return first,second


def homogeneous_index(U,V,Q):
    N=Q.degree()
    u=v=ONE
    UU=[u];VV=[v]
    for _ in range(1,N):
        u=(U*u)%Q
        v=(V*v)%Q
        UU.append(u)
        VV.append(v)
    rows=[]
    for j in range(N):
        r=(UU[N-1-j]*VV[j])%Q
        rows.append([r[k] for k in range(N)])
    return int(fmpz_mat(rows).det())


def remove_support(x,S):
    while (g:=gcd(x,S))!=1:
        x//=g
    return x


def check(a,control=None, full=True):
    n=len(a)-1
    U,V,Q=jets(a)
    N=Q.degree()
    orders=list(cyclotomic_trace_polys(n))
    assert prod((q for d,q in orders), start=ONE)==Q
    ans=[trace_smith(U,V,q) for d,q in orders]
    ds=combine_invariant_factors([z[0] for z in ans])
    c=prod(z[1] for z in ans)
    val=prod(ds)
    assert val>0 and val*c==abs(int(Q.resultant(U-V)))
    pencil=interpolate([int(Q.resultant(t*U-V)) for t in range(N+1)])
    assert c==int(pencil.content()) and int(pencil(1))==val*c
    e=fmpz_poly([int(z)//c for z in pencil.coeffs()])
    if control:
        p,depths=control
        assert vp(val,p)==sum(depths)
        assert [vp(x,p) for x in ds[-len(depths):]]==sorted(depths)
        assert all(vp(x,p)==0 for x in ds[:-len(depths)])
    ds_fast=lcm(*(int(ratio_mod(U,U-V,q).denom()) for _,q in orders))
    assert ds_fast==ds[-1]
    assert val%ds[-1]==0
    if N<=12:
        assert minor_denominator_2(U,V,orders)==(ds[-1],ds[-1]*ds[-2])
    trace=log_derivative(a)
    derivative=int(e.derivative()(1))
    assert Fraction(int(trace.numerator),int(trace.denominator))==Fraction(derivative,val)
    trace_denom=int(trace.denominator)
    assert val%trace_denom==0
    assert remove_support(gcd(val,derivative),n*ds[-2])==1
    assert remove_support(ds[-2],n*gcd(val,derivative))==1
    # The exact collision-free part of the norm and the equivalent derivative filter.
    clean=remove_support(val,2*n*ds[-2])
    assert (clean==remove_support(val,2*n*gcd(val,derivative))==
            remove_support(val,2*n*(val//ds_fast))==
            remove_support(val,2*n*(val//trace_denom)))
    fast=remove_support(val*c,2*n*(val*c//trace_denom))
    assert fast==remove_support(clean,c)==remove_support(val*c,2*n*(val*c//ds_fast))
    pair_mass=prod(d**(N-1-j) for j,d in enumerate(ds))
    if full:
        disc=abs(int(e.resultant(e.derivative()))//int(e.leading_coefficient()))
        assert disc>0
        delta=homogeneous_index(U,V,Q)
        assert n**((n-3)//2)*delta**2==disc*c**(2*(N-1))
        assert disc%remove_support(pair_mass,2*n)**2==0
        if isqrt(n)**2==n:
            assert isqrt(disc)**2==disc
    print("trace Smith",n,"control",control,"primitive bits",val.bit_length(),
          "active collision bits",ds[-2].bit_length(),"clean square",isqrt(clean)**2==clean,flush=True)
    return ds,clean


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--raw", nargs="+", type=int, default=[])
    ap.add_argument("--annihilator", action="store_true",
                    help="use real-conductor half-degree inversions with --raw")
    args=ap.parse_args()
    start=monotonic()
    if args.raw:
        for n in args.raw:
            t=monotonic()
            x,r=raw_singletons(actual(n),args.annihilator)
            print("raw singleton",n,"raw bits",r.bit_length(),"singleton bits",x.bit_length(),
                  "singleton square",isqrt(x)**2==x,"elapsed",round(monotonic()-t,2),flush=True)
        raise SystemExit(0)
    for n in (13,21,25,27,45,49,81,99,105):
        check(actual(n))
    for depths in ((1,), (1,1), (1,2)):
        ds,_=check(from_roots(49,491,depths),(491,depths))
        assert vp(ds[-1]//ds[-2],491)%2==sum(depths)%2
    print("elapsed",round(monotonic()-start,2),flush=True)
