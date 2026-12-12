"""Exact Pocklington/CRT replay for the hierarchical Band-2 construction."""
from argparse import ArgumentParser
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import resource
from time import monotonic

import sympy as sp

HERE = Path(__file__).resolve().parent


def add_class(a,m,b,n):
    assert gcd(m,n)==1
    return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n),m*n


def band_limits(N,e):
    lo=int(sp.integer_nthroot((3*N-1)//5,e)[0])+1
    hi=int(sp.integer_nthroot((7*N)//10,e)[0])
    assert 5*(lo-1)**e<3*N<=5*lo**e
    assert 10*hi**e<=7*N<10*(hi+1)**e
    return lo,hi


def root_limits(N):
    return isqrt(3*N//2-1)+1,isqrt(7*N//4-1)


def trial_prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))


def check_certificate(p,ell,L,a):
    assert trial_prime(ell) and (p-1)%L==0 and L*L>p
    t=L
    while t%ell==0:
        t//=ell
    assert t==1 and L>1
    assert 1<a<p and pow(a,p-1,p)==1
    assert gcd(pow(a,(p-1)//ell,p)-1,p)==1


def progression_prime(lo,hi,a,m,ell,L):
    small=tuple(int(p) for p in sp.primerange(2,20000))
    p0=lo+(a-lo)%m
    for k,p in enumerate(range(p0,hi+1,m),1):
        if any(p%ell0==0 for ell0 in small):
            continue
        # Isprime is only an acceleration. The returned witness is the proof.
        if not sp.isprime(p):
            continue
        for a0 in range(2,128):
            if pow(a0,p-1,p)==1 and gcd(pow(a0,(p-1)//ell,p)-1,p)==1:
                check_certificate(p,ell,L,a0)
                return p,a0,k
    raise RuntimeError(f"no certificate in the declared progression: modulus bits {m.bit_length()}")


def generate(K=7200,Y=101):
    N=1<<K
    P=prod(int(t) for t in sp.primerange(3,Y+1))
    steps=[]
    M=P
    for e in (24,6):
        lo,hi=band_limits(N,e)
        ell=next(int(t) for t in sp.primerange(Y+1,Y+100) if M%t)
        L=ell
        while L*L<=hi:
            L*=ell
        a,m=add_class(3,8,-1,M)
        a,m=add_class(a,m,1,L)
        p,b,k=progression_prime(lo,hi,a,m,ell,L)
        print("generated probe",e,p.bit_length(),"attempt",k,flush=True)
        steps.append([e,p,ell,L,b,k])
        M*=(p-1)//2
    lo,hi=root_limits(N)
    L=1<<((hi.bit_length()+1)//2)
    a,m=1,L
    for step,v in zip(steps,(2,-2),strict=True):
        a,m=add_class(a,m,v,(step[1]-1)//2)
    q,b,k=progression_prime(lo,hi,a,m,2,L)
    print("generated root",q.bit_length(),"attempt",k,flush=True)
    return {"K":K,"Y":Y,"steps":steps,"q":[q,2,L,b,k]}


def geom(n,p):
    a,b=1,0
    for k in bin(n)[2:]:
        a,b=a*a%p,b*(1+a)%p
        if k=="1":
            a,b=-2*a%p,(b+a)%p
    return b


def bit(x,p):
    t=pow(x%p,(p-1)//2,p)
    assert t in (1,p-1)
    return int(t==p-1)


def replay(data):
    K,Y,steps,qdata=(data[k] for k in ("K","Y","steps","q"))
    N=1<<K
    forbidden=[int(p) for p in sp.primerange(3,Y+1)]
    M=prod(forbidden)
    periods=[]
    rows=[]
    q,qe,qL,qbase,_=qdata
    check_certificate(q,qe,qL,qbase)
    lo,hi=root_limits(N)
    assert lo<=q<=hi and 6*N<=4*q*q<7*N
    for i,(e,p,ell,L,base,_) in enumerate(steps):
        check_certificate(p,ell,L,base)
        lo,hi=band_limits(N,e)
        assert lo<=p<=hi and 2*p**e<=q*q<3*p**e<p**(e+1)
        assert p%8==3 and p%M==M-1
        assert all(bit(t,p)==0 for t in forbidden)
        m=(p-1)//2
        assert m%2==1 and gcd(M,m)==1 and q>p
        assert pow(-2,m,p)==1
        target=2 if i==0 else -2
        assert q%m==target%m
        direct=tuple((pow(-2,n,p)-1)*pow(-3,-1,p)%p for n in (q,q*q))
        other=tuple(geom(n,p) for n in (q%m,q*q%m))
        assert direct==other
        rows.append(tuple(bit(x,p) for x in direct))
        M*=m; periods.append(m)
    assert rows==[(1,1),(0,1)]
    return periods,rows


def four_rows_control():
    count=0
    for p in (179,19,59,139):
        assert trial_prime(p) and p%8==3 and p%5==4
        m=(p-1)//2
        assert m>4 and pow(-2,m,p)==1
        for u,ans in [(1,(0,0)),(-1,(1,0)),(2,(1,1)),(-2,(0,1))]:
            v=u%m
            assert tuple(bit(geom(j,p),p) for j in (v,v*v%m))==ans
            count+=1
    return count


def main():
    t=monotonic()
    parser=ArgumentParser()
    parser.add_argument("--generate",action="store_true")
    opts=parser.parse_args()
    fixture=HERE/"hierarchical-large-support-anchor.json"
    d=generate() if opts.generate else json.loads(fixture.read_text())
    if opts.generate:
        fixture.write_text(json.dumps(d,indent=2)+"\n")
    periods,rows=replay(d)
    print("band scales",[(s[0],s[1].bit_length()) for s in d["steps"]])
    print("root digits",len(str(d["q"][0])),"cutoff",d["Y"],"rows",rows)
    print("period bits",[m.bit_length() for m in periods],"four-row controls",four_rows_control())
    print(f"{monotonic()-t:.2f}s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__=="__main__":
    main()
