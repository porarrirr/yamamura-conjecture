#!/usr/bin/env python3
"""Exact CRT projection, mixed trace markers, and actual/synthetic controls."""
from functools import cache
from math import gcd, prod
from random import Random
from itertools import product
from sympy import factorint, totient, isprime
from flint import nmod_poly as F, fmpz_poly as Z


def chi(a,p):
    v=pow(int(a)%p,(p-1)//2,p)
    assert v in (1,p-1)
    return 1 if v==1 else -1


def dot(a,b):
    return (a&b).bit_count()%2


def oddpart(n):
    return n//(n&-n)


@cache
def places(n):
    qs=tuple(map(int,factorint(n)))
    assert all(q%4==3 for q in qs)
    return qs,oddpart(int(totient(n)))


def bits(n,p):
    qs,H=places(n)
    ans=0
    for i,q in enumerate(qs):
        x=pow(p,H,q)
        assert x in (1,q-1)
        ans|=int(x==q-1)<<i
    return ans


def cube_checks():
    both=0
    for mask in range(128):
        s={x for x in range(1,8) if mask&(1<<(x-1))}
        bad=any(a^b in s for a in s for b in s)
        ls=[l for l in range(8) if all(dot(l,a) for a in s)]
        assert bad==(not ls)
        both+=bool(ls)
    print('rank-three pattern subsets, affine subsets',128,both)


def mixed_marker(f,p,n):
    X=F([0,1],p)
    k=f.degree()
    assert k%4==2
    Q=p**(k//2)
    inv2=pow(2,-1,n)
    a=X.pow_mod(((1+Q)*inv2)%n,f)
    b=X.pow_mod(((1-Q)*inv2)%n,f)
    assert a*b%f==X%f
    aT=a+a.pow_mod(n-1,f)
    bT=b+b.pow_mod(n-1,f)
    diff=aT-bT
    base=2-bT
    one=F([1],p)
    vals=[h.pow_mod((Q-1)//2,f) for h in (diff,base)]
    assert all(v in (one,-one) for v in vals)
    assert int(vals[1][0])%p==(-chi(-1,p))%p
    rho=chi(f(1),p)
    assert int(vals[0][0])%p==rho%p
    return 1 if vals[0]==vals[1] else -1


@cache
def orbit_data(n,p):
    X=F([0,1],p)
    factors=((X**n-1)//(X-1)).factor()[1]
    fs=tuple(f for f,k in factors if k==1)
    assert sum(f.degree() for f in fs)==n-1
    return tuple((f.degree(),chi(f(1),p),mixed_marker(f,p,n) if f.degree()%2==0 else 1)
                 for f in fs)


def local_data(n,p,fs,depth):
    v=sum(f*d for (f,r,c),d in zip(fs,depth))
    roots=sum(f for (f,r,c),d in zip(fs,depth) if d)
    vo=sum(f*d for (f,r,c),d in zip(fs,depth) if f%2)
    assert v%2==vo%2==0
    rho=prod(r for (f,r,c),d in zip(fs,depth) if d%2)
    ro=prod(r for (f,r,c),d in zip(fs,depth) if d%2 and f%2)
    cm=prod(c for (f,r,c),d in zip(fs,depth) if d%2 and f%2==0)
    u=chi(-1,p)
    b=bits(n,p)
    C=ro*cm*(-u)**(vo//2) if b else rho*u**(v//2)
    assert rho==(-1)**(int(bool(b))*(v//2))*u**(v//2)*C
    return v,roots,rho,C,b


def check_aggregate(n,rows):
    # rows are (p, valuation, Hasse ratio, correction, pattern).
    S=prod(pow(p,v//2,4*n) for p,v,r,C,b in rows)%(4*n)
    B=0
    ts=0
    for p,v,r,C,b in rows:
        if v//2%2:
            B^=b
            ts+=bool(b)
    assert bits(n,S)==B
    expected=prod(r for p,v,r,C,b in rows)
    for a in range(1<<len(places(n)[0])):
        missed=sum(v//2 for p,v,r,C,b in rows if b and not dot(a,b))
        ans=(-1)**(dot(a,B)+missed)*(-1)**((S-1)//2)*prod(C for p,v,r,C,b in rows)
        assert ans==expected
    active={b for p,v,r,C,b in rows if b and v//2%2}
    ok=any(all(dot(a,b) for b in active) for a in range(1<<len(places(n)[0])))
    return ok,ts%2


def mixed_checks():
    rng=Random(53361)
    totals=[0,0,0]
    for n in (9,21,33,49,77,147,231,441,1089):
        ps=[p for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59) if gcd(n,p)==1]
        for _ in range(18):
            rows=[]
            for p in ps:
                fs=orbit_data(n,p)
                depth=[rng.randrange(4) if rng.randrange(5)==0 else 0 for _ in fs]
                if sum(d*f for (f,r,c),d in zip(fs,depth))%2:
                    d=next(j for j,z in enumerate(fs) if z[0]%2)
                    depth[d]+=1
                v,k,r,C,b=local_data(n,p,fs,depth)
                if k>=2:
                    rows.append((p,v,r,C,b))
                totals[2]+=sum(int(f%2==0 and c==-1) for f,r,c in fs)
            ok,_=check_aggregate(n,rows)
            totals[0]+=1
            totals[1]+=not ok
    print('synthetic aggregates / no affine character / mixed marker records',totals)


def synthetic_triple(n,ps,abc):
    p1,p2,p3=ps
    a,b0,c=abc
    trace=Z([-1,-2,1,1])
    value=Z([a,b0,c])
    assert int(trace.resultant(value))==p2
    rows=[]
    for p,q,b in ((p1,3,1),(p2,7,2),(p3,3,3)):
        assert isprime(p) and p%4==1 and bits(n,p)==b
        assert all(p%r**2==(-1 if b&(1<<i) else 1)%r**2
                   for i,r in enumerate(places(n)[0]))
        X=F([0,1],p)
        phi=F([1]*q,p)
        if q==3:
            # Value p1*p3 on the order-three packet.
            h=phi
            divided=(p1*p3)//p
        else:
            # Value B(y+y^(-1)) on the order-seven packet.
            # Numerator y²*B(y+y^(-1)) has coefficients
            # c,b,a+2*c,b,c in ascending order.
            num=F([c,b0,a+2*c,b0,c],p)
            h=phi.gcd(num)
            tr=F(list(trace),p)
            v=F(list(value),p)
            lin=tr.gcd(v)
            assert lin.degree()==1
            root=(-int(lin[0]))%p
            rp=(root-int(trace(root))*pow(int(trace.derivative()(root)),-1,p))%(p*p)
            assert int(trace(rp))%(p*p)==0 and int(value(rp))%p==0
            divided=(int(value(rp))%(p*p))//p
        assert divided%p and h.degree()==2 and len(h.factor()[1])==1
        # The divided units lie in F_p and have square quadratic norm.
        rho=chi(h(1),p)
        assert rho==-1 and chi(h.resultant(h.derivative()),p)==-1
        fs=((2,rho,mixed_marker(h,p,n)),)
        v,k,r,C,bb=local_data(n,p,fs,[1])
        assert (v,k,r,C,bb)==(2,2,-1,1,b)
        rows.append((p,v,r,C,b))
    assert check_aggregate(n,rows)==(False,1)
    S=prod(p for p,v,r,C,b in rows)
    assert S%(4*n)==1
    assert prod(r for p,v,r,C,b in rows)==-1
    print('complete synthetic tame support at',n,': primes',p1,p2,p3,
          'exact real norm',p2,'S mod 4n',S%(4*n),'product (-1,+1)')


def actual_split(n,p,want):
    P=1
    while P*p<=n:P*=p
    X=F([0,1],p)
    H=F([0]+[pow(j,-1,p) for j in range(1,n//P+1)],p)
    G=F([1]*n,p)
    g=G.gcd(H)
    roots=[a for a in range(2,p) if g(a)==0]
    assert roots==want and g.degree()==2
    values=[]
    for a in roots:
        N=p*p
        z=pow(a,p,N)
        assert pow(z,n,N)==1
        w=P; zpow=1
        for j in range(1,n+1):
            zpow=zpow*z%N
            h=j;s=P
            while h%p==0:h//=p;s//=p
            w=(w+s*pow(h,-1,N)*zpow)%N
        assert w%p==0 and w!=0
        values.append(w//p)
    b=prod(values)
    regular=int((G//g).resultant(H))
    assert chi(regular*b,p)==1
    r=chi(g(1),p)
    a=chi(b*g.resultant(g.derivative()),p)
    assert (a,a*r)==(-1,1)
    fs=tuple((1,chi(1-x,p),1) for x in roots)
    v,k,r,C,B=local_data(n,p,fs,[1,1])
    assert check_aggregate(n,[(p,v,r,C,B)])[0]
    print('actual',n,p,'roots',roots,'units',values,'pattern',B,'correction',C,'ratio',r)


if __name__=="__main__":
    cube_checks()
    mixed_checks()
    synthetic_triple(231**2,(166013,87121,253133),(37,50,26))
    synthetic_triple(21**2,(197,7741,881),(-17,-18,4))
    actual_split(231**2,43,[15,35])
    actual_split(237**2,1423,[1054,1205])
