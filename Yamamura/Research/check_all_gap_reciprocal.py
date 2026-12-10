"""Trace-space exact reciprocal stationary-pair obstruction and controls."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm, comb, prod
from time import monotonic
import resource
import sympy as sp
from flint import fmpq_poly, fmpz_poly, fmpz_mod_poly_ctx

IQ=fmpz_poly([0,1])


def traces(n):
    C=[fmpz_poly([2]),IQ]
    for _ in range(2,n+1):
        C.append(IQ*C[-1]-C[-2])
    return C[:n+1]


def trace_polynomial(g):
    k=g//2
    C=traces(k)
    L=lcm(*range(1,g))
    P=L*C[k]+sum((L//j)*C[abs(k-j)] for j in range(1,g))
    return P//int(P.content())


def trace_at(q, e, M):
    # Return C_e(q) in the quotient. Binary doubling sends (C_j,C_{j+1})
    # to (C_{2j},C_{2j+1}) or (C_{2j+1},C_{2j+2}).
    a,b=2+q*0,q
    for bit in bin(e)[2:]:
        c=(a*a-2)%M
        d=(a*b-q)%M
        if bit=="0":
            a,b=c,d
        else:
            a,b=d,(b*b-2)%M
    return a


def composite_remainder(P,x,M):
    t=x*0
    for j in reversed(range(P.degree()+1)):
        t=(t*x+P[j])%M
    return t


def seed(g,P):
    H=fmpq_poly(P)
    x=fmpq_poly([0,1])
    z=trace_at(x,g,H)
    R=composite_remainder(H,z,H)
    # In the unlikely event that the first resultant vanishes, retain a
    # Bezout combination of the powers through g; each composition is
    # taken in the fixed trace quotient.
    if H.gcd(R).degree()>0:
        G=[R]
        for _ in range(g):
            z=composite_remainder(fmpq_poly(traces(g)[g]),z,H)
            G.append(composite_remainder(H,z,H))
            D=H
            for A in G:
                D=D.gcd(A)
            if D.degree()==0:
                break
        assert D.degree()==0
        for t in range(1,(len(G)-1)*P.degree()+2):
            R=sum(t**j*A for j,A in enumerate(G))
            if H.gcd(R).degree()==0:
                break
    D=R.denom()
    C=abs(int(P.resultant(fmpz_poly([(v*D).numerator for v in R.coeffs()]))))
    assert C>0
    for d in range(2,g+1):
        while (r:=gcd(C,d))>1:
            C//=r
    return C


class Nonunit(Exception):
    pass


def monic(H,m):
    if H.is_zero():
        return H
    a=int(H.leading_coefficient())
    e=gcd(a,m)
    if e!=1:
        raise Nonunit(e)
    return H*pow(a,-1,m)


def gcd_poly(A,B,m):
    A,B=monic(A,m),monic(B,m)
    while not B.is_zero():
        A,B=B,monic(A%B,m)
    return A


def stable(P,g,m):
    C=fmpz_mod_poly_ctx(m)
    x=C([0,1])
    H=monic(C(P.coeffs()),m)
    while H.degree()>0:
        z=trace_at(x,g,H)
        E=gcd_poly(H,H.compose_mod(z,H),m)
        if E==H:
            break
        assert E.degree()<H.degree()
        H=E
    return H


def supported(P,g,C):
    stack=[C]
    out=[]
    nb=0
    while stack:
        m=stack.pop()
        if m==1:
            continue
        nb+=1
        try:
            H=stable(P,g,m)
        except Nonunit as exc:
            d=int(exc.args[0])
            assert 1<d<m
            a=m
            while (b:=gcd(d,a))>1:
                a//=b
            if a>1:
                assert gcd(a,m//a)==1
                stack.extend([a,m//a])
            else:
                stack.append(d)
            continue
        if H.degree()>0:
            out.append(m)
    return out,nb


@lru_cache(None)
def exact_prime(p):
    if p<1000000:
        return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
    if p.bit_length()>128 or not sp.isprime(p):
        return False
    fs=split_with_trial(p-1)
    F=prod(int(q)**a for q,a in fs.items() if exact_prime(int(q)))
    if F**2<=p:
        return False
    for q in fs:
        if not exact_prime(int(q)):
            continue
        if not any(pow(t,p-1,p)==1 and gcd(pow(t,(p-1)//int(q),p)-1,p)==1
                   for t in range(2,100)):
            return False
    return True


def lift_trace(H,C):
    d=H.degree()
    v=[0]*(2*d+1)
    for j,a in enumerate(H.coeffs()):
        for i in range(j+1):
            v[d-j+2*i]+=int(a)*comb(j,i)
    return C(v)


def collision(g,p,P):
    n=p-g
    C=fmpz_mod_poly_ctx(p)
    x=C([0,1])
    H=lift_trace(stable(P,g,p),C)
    if H.degree()<=0 or n<=1:
        return ([],0)
    H=H.gcd(x.pow_mod(n,H)-1)
    if H(1)==0:
        H=H//(x-1)
    d=H.degree()
    if d<=0:
        return ([],0)
    # Integral finite logarithm in an arbitrary monic lift.
    U=fmpz_mod_poly_ctx(p*p)
    y=U([0,1])
    K=U([int(a) for a in H.coeffs()])
    R=(1-y.pow_mod(p,K)-(1-y).pow_mod(p,K))%K
    assert all(int(v)%p==0 for v in R.coeffs())
    f=C([int(v)//p for v in R.coeffs()])
    f+=C([1]+[pow(g-j,-1,p) for j in range(1,g)])%H
    G=H.gcd(f)
    if G.degree()<=0:
        return ([],d)
    return ([int(x) for x in G.coeffs()],d)


def direct(n,p):
    C=fmpz_mod_poly_ctx(p)
    F=[1]+[pow(j,-1,p) for j in range(1,n+1)]
    H=C([1]*n).gcd(C(F)).gcd(C(F[::-1]))
    return [int(x) for x in H.coeffs()] if H.degree()>0 else []


SMALL=list(map(int,sp.primerange(2,20001)))


def split_with_trial(n):
    acc={}
    for q in SMALL:
        if q*q>n:
            break
        if n%q:
            continue
        e=0
        while n%q==0:
            n//=q
            e+=1
        acc[q]=e
    if n>1:
        acc[n]=acc.get(n,0)+1
    return acc


def exact_sieve(n):
    s=bytearray(b"\1")*(n+1)
    s[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if s[p]:
            s[p*p::p]=b"\0"*((n-p*p)//p+1)
    return s


def square_scan(max_gap,max_s):
    primes=exact_sieve(max_s**2+max_gap)
    polys={g:trace_polynomial(g) for g in range(2,max_gap+1,2)}
    rows=0
    hits=[]
    for s in range(3,max_s+1,2):
        n=s*s
        for g,P in polys.items():
            p=n+g
            if not primes[p]:
                continue
            rows+=1
            h,d=collision(g,p,P)
            if h:
                hits.append((s,g,p,h))
    print("square scan",max_s,max_gap,"prime rows",rows,"hits",hits,flush=True)


def scan(max_gap):
    counts=Counter()
    events=[]
    for g in range(2,max_gap+1,2):
        P=trace_polynomial(g)
        S=seed(g,P)
        out,nodes=supported(P,g,S)
        primes=set()
        unresolved=set()
        for m in out:
            factors=split_with_trial(m)
            assert prod(int(q)**a for q,a in factors.items())==m
            for q in map(int,factors):
                (primes if exact_prime(q) else unresolved).add(q)
        hit=[]
        for p in sorted(primes):
            H,d=collision(g,p,P)
            counts["prime"]+=1
            counts["torsion_candidates"]+=bool(d)
            if H:
                hit.append((p,p-g,H))
                events.append((g,p,p-g,isqrt(p-g)**2==p-g))
        print("gap",g,"seed_bits",S.bit_length(),"nodes",nodes,"primes",len(primes),
              "unresolved_bits",sorted(m.bit_length() for m in unresolved),"hits",hit,flush=True)
        counts["open_gaps"]+=bool(unresolved)
        counts["hits"]+=len(hit)
        counts["nodes"]+=nodes
    print("total",dict(counts),"events",events,flush=True)


def controls():
    tests=pos=cycl=0
    for g in range(2,82,2):
        P=trace_polynomial(g)
        # Entire possible order range by phi(m)>=sqrt(m/2).
        # The proof uses valuations; this check samples the exact cyclotomic
        # factors that can occur, including even-order ones.
        d=g//2
        Q=fmpz_poly([0])
        X=IQ
        for j,a in enumerate(P.coeffs()):
            Q += fmpz_poly([0]*(d-j)+[a])*((X*X+1)**j)
        L=lcm(*range(1,g))
        raw=L*(1+X**g)+sum((L//j)*(X**j+X**(g-j)) for j in range(1,g))
        assert Q*int(raw.content())==raw
        for k in range(1,2*g*g+1,2):
            # Cheap direct exclusions; actual full-degree tests only when
            # the reduction at 2 permits this odd order.
            T=1<<((g-1).bit_length()-1)
            if g>2 and (g==2*T or (2*T-g)%k):
                continue
            A=fmpz_poly.cyclotomic(k)
            assert not (Q%A).is_zero()
            cycl+=1
        for p in map(int,sp.primerange(g+3,160)):
            H,_=collision(g,p,P)
            assert H==direct(p-g,p)
            tests+=1
            pos+=bool(H)
    three=0
    for g in range(2,258,2):
        P=trace_polynomial(g)
        for p in map(int,sp.primerange(4*g+1,4*g+1000)):
            C=fmpz_mod_poly_ctx(p)
            H=C(P.coeffs())
            if H.degree()!=P.degree():
                continue
            t=C([0,1])
            for _ in range(3):
                t=trace_at(t,g,H)
            if H.gcd(H.compose_mod(t,H)).degree()==0:
                three+=1
                break
        else:
            raise AssertionError(("third-iterate not certified mod small primes",g))
    return tests,pos,cycl,three


if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("--max-gap",type=int,default=64)
    a.add_argument("--skip-controls",action="store_true")
    a.add_argument("--max-s",type=int,default=501)
    arg=a.parse_args()
    t=monotonic()
    if not arg.skip_controls:
        print("independent exact controls",controls(),flush=True)
    scan(arg.max_gap)
    if arg.max_s:
        square_scan(arg.max_gap,arg.max_s)
    print("seconds",monotonic()-t,"peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

