#!/usr/bin/env python3
"""Fast prime-side Jacobi rows and exact screened rank certificates."""
import json
import sys
from pathlib import Path

from flint import nmod_poly
from sympy import divisors, isprime, primerange
from check_square_root_jacobi import (add_rank,clear_screen,fold,power_sum,
                                    small_screen,strict_q3)
from time import monotonic

def probe_prime(s,p,ds,step):
    assert p%step==1
    n=s*s
    b=n
    while b>=p:b//=p
    coeff=[1 if p>n else 0,1]+[0]*(b-1)
    for j in range(2,b+1):
        coeff[j]=p-(p//j)*coeff[p%j]%p
    H=nmod_poly(coeff,p)
    sign={}
    if p<=n:
        x=nmod_poly([0,1],p)
        A=int(H.leading_coefficient())
        for d in ds:
            _,r=power_sum(x,d,H)
            if not r:return None
            result=int(H.resultant(r))*pow(A,d-1-r.degree(),p)%p
            if not result:return None
            sign[d]=((pow(result,(p-1)//2,p)==p-1)+sum(sign[e] for e in divisors(d)[1:-1]))%2
    else:
        for d in ds:
            row=nmod_poly(coeff if len(coeff)<=d else fold(coeff,d,p),p)
            result=int(nmod_poly([1]*d,p).resultant(row))
            if not result:return None
            sign[d]=((pow(result,(p-1)//2,p)==p-1)+sum(sign[e] for e in divisors(d)[1:-1]))%2
    return sum(a<<i for i,a in enumerate(sign.values()))

def prime_scan(s,step,limit,verbose=False):
    start=monotonic()
    ns=s*s
    D=divisors(ns)[1:]
    P=[p for p,_ in small_screen(s)]
    print('screen',s,'length',len(P),'elapsed',round(monotonic()-start,3),P,flush=True)
    piv={};basis={};found=[];probes={}
    for p in primerange(3,limit+1):
        if p%step!=1 or p in P:continue
        c=sum((pow(p,(q-1)//2,q)==q-1)*2**i for i,q in enumerate(P))
        d=probe_prime(s,p,D,step)
        if d is None:continue
        k=len(probes)
        probes[k]=p
        z=clear_screen(piv,c,d,1<<k)
        if z is not None:
            r,w=z
            if add_rank(basis,r):
                comb=[probes[i] for i in range(w.bit_length()) if w>>i&1]
                found.append((comb,r))
                if verbose:
                    print('independent',s,p,r,'rank',len(basis),'seconds',round(monotonic()-start,3),flush=True)
                if len(basis)==len(D):break
    print(f"s={s}, probes={len(probes)}, rank={len(found)}/{len(D)}, "
          f"full={any(r.bit_count()%2 for _,r in found)}, "
          f"seconds={monotonic()-start:.2f}",flush=True)
    return found

def authored():
    cert=json.loads(Path(__file__).with_name("square_root_prime_rows.json").read_text())
    t=monotonic()
    for rec in cert:
        s,step,rows=rec["s"],rec["step"],rec["rows"]
        n=s*s
        assert strict_q3(n)
        ds=divisors(n)[1:]
        screen=[p for p,_ in small_screen(s)]
        probes=sorted({p for ps,_ in rows for p in ps})
        data={}
        for p in probes:
            assert isprime(p) and p%step==1 and p not in screen
            r=probe_prime(s,p,ds,step)
            assert r is not None
            c=sum((pow(p,(q-1)//2,q)==q-1)<<i for i,q in enumerate(screen))
            data[p]=c,r
        basis={}
        full=False
        for ps,expected in rows:
            c=r=0
            for p in ps:
                b,a=data[p]
                c^=b
                r^=a
            assert c==0 and r==expected and add_rank(basis,r)
            full=full or r.bit_count()%2==1
        assert full and len(basis)==len(ds)==rec["size"]
        print(f"s={s}: rank {len(basis)}/{len(ds)} above {n}; "
              f"{len(probes)} probes; {len(screen)} small-prime screen",flush=True)
    print(f"prime row replay {monotonic()-t:.2f} s",flush=True)


if __name__=="__main__":
    if len(sys.argv)==1:authored()
    else:
        s=int(sys.argv[1]);assert strict_q3(s*s)
        prime_scan(s,int(sys.argv[2]),int(sys.argv[3]),True)
