#!/usr/bin/env python3
"""Exact dual-character full-discriminant witnesses above degree for q<=4096."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor

from check_upper_tame_odd_part import (
    band, cyclotomic_poly, divide, geom_gcd, isqrt, lcm, odd_roots,
    Poly, prime, probe, shortlist, symbols, harmonic_hit,
)


def lower_support(q):
    n=q*q
    out=[]
    count=0
    for h,a,_ in odd_roots(q):
        for p in range(a,n//(h+1)+1,q):
            if p<h+2 or not prime(p):
                continue
            b=band(n,p)
            if b<h+1:
                continue
            count+=1
            if b==2:
                hit=pow(p-2,q,p)==1 and p-2!=1
            else:
                f=[pow(i,-1,p) for i in range(1,b+1)]
                g=geom_gcd(f,q,p)
                if sum(g)%p==0:
                    g,r=divide(g,[p-1,1],p)
                    assert not r
                hit=len(g)>1
            if hit:
                out.append(p)
    return out,count


def full_cut(q,lows):
    n=q*q
    probes=[]
    for p in range((5*n//12)|1,n//2+1,2):
        if p in lows or not prime(p):
            continue
        a,b=probe(q,p)
        if 0 in (a,b):
            continue
        assert band(n,p)==2
        probes.append((p,a*b<0))
        if len(probes)>=24:
            break
    total=sum(s<<i for i,(_,s) in enumerate(probes))
    basis={}
    def reduce(v):
        # Remove every pivot, including ones below a nonpivot high bit.
        for j in sorted(basis,reverse=True):
            if v>>j&1:
                v^=basis[j]
        return v
    fingerprints=[]
    for r in lows:
        v=sum((pow(r,(p-1)//2,p)==p-1)<<i for i,(p,_) in enumerate(probes))
        fingerprints.append(v)
        u=reduce(v)
        if u:
            basis[u.bit_length()-1]=u
    residual=reduce(total)
    if not residual:
        return None
    j=residual.bit_length()-1
    dual=sum(((reduce(1<<i)>>j)&1)<<i for i in range(len(probes)))
    assert (dual&total).bit_count()%2==1
    assert all((dual&v).bit_count()%2==0 for v in fingerprints)
    return dual,[p for p,_ in probes]


def exact_25_cut():
    n=25; L=lcm(*range(1,n+1)); x=symbols("x")
    f=Poly.from_list([L//i for i in range(n,0,-1)]+[L],x,domain="ZZ")
    D=1
    for d in (5,25):
        D*=int(Poly(cyclotomic_poly(d,x),x,domain="ZZ").resultant(f))
    for p in range(2,n+1):
        if prime(p):
            while D%p==0:
                D//=p
    return isqrt(D)**2!=D


def check_one(q):
    for p,h,_ in shortlist(1,q):
        if prime(p):
            assert harmonic_hit(q,p,band(q*q,p))==[1]
    lows,t=lower_support(q)
    dual=full_cut(q,lows) if q!=5 else exact_25_cut()
    return q,t,lows,dual


def roots():
    for u in range(1,512,2):
        for e in range(1,13):
            q=1+u*2**e
            if q>4096:
                break
            if not prime(q):
                continue
            n=q*q; k=n.bit_length()-1
            if 6*2**k<=4*n<7*2**k:
                yield q


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--jobs",type=int,default=1)
    args=parser.parse_args()
    num=tests=0
    bad=[]
    qs=list(roots())
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for q,t,lows,dual in pool.map(check_one,qs):
            tests+=t
            num+=dual is not None and dual is not False
            if dual is None or dual is False:
                bad.append(q)
            print(q,t,lows,dual,flush=True)
    print("full cut",num,"unresolved",bad,"lower p-tests",tests)


if __name__=="__main__":
    main()
