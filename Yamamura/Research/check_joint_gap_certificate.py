#!/usr/bin/env python3
"""Construct joint actual 109/379 gap-two collisions using certified log bounds."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
from runpy import run_path
from time import monotonic

from flint import nmod_poly as Poly
from check_split_collision_digits import TRACE_SHA, freeze, prefix_val, roots

N109=980876310381**2
S109=980876310381
K109=(37,31,10,1)
K379=(261,140,121,3)
R109=(27,80)
t0=monotonic()
def msg(*x):
    print(round(monotonic()-t0,3),*x,flush=True)


def legendre(a,p):
    out=pow(int(a)%p,(p-1)//2,p)
    return -1 if out==p-1 else out


def leading(n,p,b,critical=None):
    X=Poly([0,1],p)
    H=Poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    G=H.gcd(X.pow_mod(n,H)-1)
    if not G(1):
        G//=X-1
    if critical is not None:
        prod=Poly([1],p)
        for r in critical:
            prod*=X-r
        assert G==prod
    f=H*(X-1)*G
    div=(X-1)*G
    S,R=divmod(X.pow_mod(n,f)-1,div)
    assert R.is_zero()
    extra=n-div.degree()-S.degree()
    u=int(S.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,H.degree()*extra,p)%p
    assert u
    T=lcm(2,p,*(p**g.degree()-1 for g,k in f.factor()[1] if g!=X))
    assert all(k<p for g,k in f.factor()[1] if g!=X)
    return u,G,T


@lru_cache(None)
def core_log_ratio(r):
    z=(r-1)/(r+1)
    assert 0<=z<=Q(1,3)
    m=66
    T=2*sum(z**(2*i+1)/Q(2*i+1) for i in range(m))
    E=2*z**(2*m+1)/(Q(2*m+1)*(1-z*z))
    return T,T+E


@lru_cache(None)
def logr(n,q):
    def ln(x):
        j=x.bit_length()-1
        a,b=core_log_ratio(Q(2))
        c,d=core_log_ratio(Q(x,1<<j))
        return a*j+c,b*j+d
    l,u=ln(n);v,w=ln(q)
    assert v>0
    return l/w,u/v


def add(t,u):return t[0]+u[0],t[1]+u[1]
def sub(t,u):return t[0]-u[1],t[1]-u[0]
def scale(k,t):
    assert k>=0
    return k*t[0],k*t[1]
def fl(x):return x.numerator//x.denominator


def floor_sum(n,m,a,b):
    """Sum ((a*i+b)//m, i=0..n-1), by the Euclidean algorithm."""
    ra,a=divmod(a,m)
    rb,b=divmod(b,m)
    acc=ra*n*(n-1)//2+rb*n
    while True:
        q,a=divmod(a,m);acc+=q*n*(n-1)//2
        q,b=divmod(b,m);acc+=q*n
        h=a*n+b
        if h<m:
            return acc
        n,b=divmod(h,m)
        m,a=a,m


def floor_controls():
    from random import Random
    rnd=Random(109379)
    for i in range(300):
        n,m=rnd.randrange(200),rnd.randrange(1,200)
        a,b=rnd.randrange(-300,300),rnd.randrange(-300,300)
        assert floor_sum(n,m,a,b)==sum((a*k+b)//m for k in range(n))


def find_exponents(B109,B379):
    alpha=logr(379,109)
    shift=sub(logr(B379,109),logr(B109,109))
    width=sub(sub(logr(B109+1,109),logr(B109,109)),
              sub(logr(B379+1,109),logr(B379,109)))
    M=10**54
    A=fl(M*alpha[0])
    B=fl(M*shift[0])
    e0,e1=10**23,fl(M*width[0])-10**23
    assert 0<e0<e1<M
    def count(n):
        return floor_sum(n,M,A,B+M-e0)-floor_sum(n,M,A,B+M-e1)
    limit=1<<42
    assert count(limit)>0
    def kth(k):
        lo,hi=0,limit
        while hi-lo>1:
            mi=(lo+hi)//2
            if count(mi)<k:lo=mi
            else:hi=mi
        return hi-1
    for k in range(1,min(100,count(limit))+1):
        E=kth(k)
        # The search above is only a locator. All conclusions are certified
        # with rational interval arithmetic on the original logs.
        x=add(scale(E,alpha),shift)
        F=fl(x[0])
        if not (x[0]>F and x[1]<F+width[0]):
            continue
        lo=add(scale(E,logr(379,2)),logr(B379,2))
        hi=add(scale(E,logr(379,2)),logr(B379+1,2))
        u=fl(lo[0])
        L=sub(logr(3,2),(Q(1),Q(1)))
        U=sub(logr(7,2),(Q(2),Q(2)))
        if lo[0]>u+L[1] and hi[1]<u+U[0]:
            msg('certified phase exponents E379 E109 dyadic',E,F,u,'hit number',k)
            return E,F,u
    raise AssertionError('no joint phase in tested interval locators')


def merge(a,m,b,n):
    g=gcd(m,n)
    assert (b-a)%g==0
    h=lcm(m,n)
    if n==g:return a%h,h
    u=(b-a)//g*pow(m//g,-1,n//g)%(n//g)
    return (a+m*u)%h,h


def find_external(E,B,a,T):
    for q in (13,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71):
        lo=add(scale(E,logr(379,q)),logr(B,q))
        hi=add(scale(E,logr(379,q)),logr(B+1,q))
        e=fl(lo[0])
        if fl(hi[1])!=e:continue
        b=next((j for j in range(1,q) if lo[0]>e+logr(j,q)[1]
                and hi[1]<e+logr(j+1,q)[0]),None)
        if b is None:continue
        _,_,Tq=leading(1,q,b)
        # The period includes the possible extra factor X-1 and all factors
        # of H_b. At a successful row there is no stationary contact.
        common=gcd(T,Tq)
        base=a%common
        for i in range(min(2000,Tq//common)):
            z=base+i*common
            if z%2==0 or not z%q:continue
            u,G,Tj=leading(z*z,q,b)
            if G.degree()==0 and legendre(u,q)==-1:
                assert Tj==Tq
                r,P=merge(a,T,z,Tq)
                msg('third, genuine rational unit witness',q,b,e,u,
                    'small residue',z,'augmented CRT bits',P.bit_length())
                return r,P,q,b,e,u
    raise AssertionError('no independent third-place witness')


def join_digits(ds,p):
    return sum(x*p**(len(ds)-1-i) for i,x in enumerate(ds))


def main(trace=None):
    floor_controls()
    r109,g109,T109=leading(N109,109,K109[0],R109)
    assert r109==77
    source=94941
    r379,g379,T379=leading(source**2,379,K379[0],roots)
    assert T379==freeze() and r379==231
    a,T=merge(S109,T109,source,T379)
    assert a%2 and a%109 and a%379
    assert N109%27==0 and not S109%9 and S109%27 and source%63==0 and source%189
    B109=join_digits(K109,109)
    B379=join_digits(K379,379)
    E,F,u=find_exponents(B109,B379)
    r,P,*ext=find_external(E,B379,a,T)
    # A strict interval between integer classes has length > P. No enormous
    # power is materialized; 379>2^8 yields the stated spacing bound.
    assert 8*(E//2)>(2*(B379+1)*(P+2)).bit_length()
    # Holding the 379 top digits holds both split depth and divided units.
    assert prefix_val(K379,196)==379**3*222
    assert prefix_val(K379,225,2)==379*102
    assert prefix_val(K109,27,p0=109)==109**3*17
    assert prefix_val(K109,80,2,p0=109)==109*61
    assert r109*17*61%109==61 and legendre(61,109)==1
    unit379=r379*222*102%379
    assert legendre(unit379,379)==1
    for p,u,v,x,y,sign in ((109,17,61,27,80,-1),(379,222,102,196,225,1)):
        assert legendre(-u*v,p)==sign
        assert sign*legendre((1-x)*(1-y),p)==1
    msg('joint local 109 depths (3,1), square unit 61, signs (-1,+1)')
    msg('joint local 379 depths (3,1), square unit',unit379,'signs (+1,+1)')
    if trace:
        assert sha256(trace.read_bytes()).hexdigest()==TRACE_SHA
        H=run_path(str(trace))
        assert H['trace_profile'](N109,109)[:4]==(True,(-1,1),4,61)
    # Put L=B379*379^E, s0=ceil(sqrt(L)), s=s0+((r-s0) mod P), n=s².
    def digest(k):
        return sha256(k.to_bytes((k.bit_length()+7)//8,'big')).hexdigest()
    assert digest(P)=='fc847db9027a7e48874255cd6298f3a3af50ce62b92d1e74dc982161cda3f0db'
    assert digest(r)=='a98fa03f0548477f9a410f3de1312b3b98ea2c15f7bda2aa72b26afdc9e8274e'
    msg('short certificate B379,E,r,P bits',B379,E,r.bit_length(),P.bit_length())
    msg('concrete symbolic remainder and modulus digests',digest(r),digest(P))
    assert ext[0]!=109 and ext[0]!=379
    return (B379,E,r,P,tuple(ext))

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--trace-helper',type=Path)
    args=parser.parse_args()
    main(args.trace_helper)
