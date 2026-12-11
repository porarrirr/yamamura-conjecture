"""Exact tests for signed Frobenius contraction at actual harmonic probes."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
import resource
import time

from sympy import Poly, Symbol, divisors, factorint, isprime, n_order, primerange, sqrt_mod

X=Symbol("X")


def P(z,p):
    return Poly(z,X,modulus=p)


def euler(a,p):
    v=pow(a%p,(p-1)//2,p)
    assert v in (0,1,p-1)
    return -1 if v==p-1 else v


def q3(n):
    m=1<<(n.bit_length()-1)
    return 6*m<=4*n<7*m


def Kb(b,p):
    return Poly.from_list([b*pow(i,-1,p)%p for i in range(b,0,-1)],X,modulus=p)


def power(a,n,K):
    out=P(1,K.get_modulus())
    while n:
        if n&1:
            out=(out*a).rem(K)
        a=(a*a).rem(K)
        n//=2
    return out


def Smod(n,K):
    p=K.get_modulus()
    u,v,a,b=P(1,p),P(0,p),P(X,p),P(1,p)
    while n:
        if n&1:
            u,v=(u*a).rem(K),(v+u*b).rem(K)
        a,b=(a*a).rem(K),(b+a*b).rem(K)
        n//=2
    return v


def geom_norm(n,K):
    return int(K.resultant(Smod(n,K)))%K.get_modulus()


def v2(n):
    assert n>0
    return (n&-n).bit_length()-1


@cache
def order_table(p):
    assert p>3 and isprime(p) and euler(-39,p)==-1
    b=3
    K=Kb(b,p)
    x=P(X,p)
    T=p*p-1
    for q in set(factorint(p-1))|set(factorint(p+1)):
        while T%q==0 and power(x,T//q,K)==P(1,p):
            T//=q
    A=int(n_order(3,p))
    B=T//gcd(T,p-1)
    assert A==T//gcd(T,p+1)
    assert power(x,T,K)==P(1,p) and all(power(x,T//q,K)!=P(1,p) for q in factorint(T))
    assert power(x,p+1,K)==P(3,p)
    return A,B,T


def q3_intervals(p,e,b):
    L=b*p**e
    H=(b+1)*p**e
    for k in range(L.bit_length()-1,H.bit_length()):
        den=1<<k
        m=max(L,(6*den+3)//4)
        r=min(H,(7*den+3)//4)
        if m<r:
            yield isqrt(m-1)+1,isqrt(r-1)


def inert_probe(v,p,e,s):
    A,B,T=order_table(p)
    b=3
    n=s*s
    assert s%2 and 3*p**e<=n<4*p**e and q3(n)
    assert (n+v*p)%T==0 and (n+v)%T != 0
    assert (n+v)%A==0 and (n-v)%B==0
    K=Kb(3,p)
    a=geom_norm(n,K)
    c=geom_norm(v,K)
    assert a==c*pow(b,-v,p)%p and euler(a,p)==-1
    # A second exact route: evaluate the unexpanded Euler residue by the
    # two conjugate coefficients in the quadratic quotient.
    f=Smod(n,K)
    u,z=int(f.nth(0)),int(f.nth(1))
    assert a==(u*u-3*pow(2,-1,p)*u*z+3*z*z)%p
    if v==1:
        assert p%24==7 and euler(3,p)==-1 and T==A*B
        assert (n+1)%(A//2)==0 and (n-1)%(B>>v2(B))==0
        assert v2(n-1)==v2(p+1)
        assert n%8==1 and (n+1)%8!=0
    return v,p,e,s,n,T,A,B,a


def divisor_pair_probes(s):
    # Exact shortlist for the moving v=1 inert rule in the sector p<T.
    n=s*s
    w=v2(n-1)
    out=[]
    tested=0
    for A0 in divisors((n+1)//2):
        if A0==1:continue
        for B0 in divisors((n-1)>>w):
            assert gcd(A0,B0)==1
            T=(1<<(w+1))*A0*B0
            p=(-n)%T
            tested+=1
            if p<7 or p%24!=7 or v2(p+1)!=w or not isprime(p):
                continue
            e=0
            f=n
            while f>=p:
                e+=1;f//=p
            if f!=3 or not e or euler(-39,p)!=-1:
                continue
            if order_table(p)!=(2*A0,(1<<w)*B0,T):
                continue
            out.append((p,e,T))
    return tested,sorted(set(out))


def scan_bound(limit):
    eligible=Counter()
    hit=Counter()
    for p in primerange(5,limit+1):
        if p in (11,13) or euler(-39,p)!=-1:
            continue
        K=Kb(3,p)
        A,B,T=order_table(p)
        for v in (1,2,3,5,7):
            u=geom_norm(v,K)*pow(3,-v,p)%p
            if euler(u,p)!=-1 or (v*p-v)%T==0:
                continue
            rs=sqrt_mod(-v*p,T,all_roots=True)
            rs=[s for s in rs if T%2 or s%2]
            if not rs:
                continue
            eligible[v]+=1
            if v==1:
                assert p%24==7 and T%8==0
                assert all(q%4==1 for q in factorint(A//2))
            active=False
            for e in range(1,6):
                for L,H in q3_intervals(p,e,3):
                    for r in rs:
                        s=L+(r-L)%T
                        if s%2==0:s+=T
                        if s<=H and s%2:
                            assert (s*s+v*p)%T==0 and q3(s*s)
                            active=True
                            break
                    if active:break
                if active:
                    hit[(v,e)]+=1
                    break
    return dict(eligible),dict(sorted(hit.items()))


def affine_controls(X0,L):
    groups={}
    for p in range(X0,2*X0):
        for s in range(isqrt(3*p*p-1)+1,2*p):
            c=Fraction(s*s+p,p*p-1)
            a,b=c.numerator,c.denominator
            if b>L:continue
            x=2*a*p-b;y=2*s
            assert x*x-a*b*y*y==b*b+4*a*a
            root=Fraction(x,y)
            if isqrt(a*b)**2==a*b: assert p<34*L
            assert root not in groups.setdefault(c,set())
            groups[c].add(root)
    return sum(map(len,groups.values())),len(groups)


def atom(d,p):
    ns,ds=1,1
    fs=tuple(factorint(d))
    for j in range(len(fs)+1):
        for q in combinations(fs,j):
            r=d//prod(q)
            v=(pow(2,r,p)+1)%p
            assert v
            if j%2:ds=ds*v%p
            else:ns=ns*v%p
    return ns*pow(ds,-1,p)%p


def grouped_p19():
    anchors=[((17,),7,3),((17,53),1033,9),((17,53,71),61,10),
             ((17,53,71,89),61,13)]
    out=[]
    for seeds,k,e in anchors:
        p=19
        s=k*prod(seeds);n=s*s
        assert all(q%9==8 and isprime(q) for q in seeds)
        assert isprime(k) and k%18==7 and s%p and q3(n) and 2*p**e<=n<3*p**e
        D=[d for d in divisors(n) if d>1]
        neg=[d for d in D if euler(atom(d,p),p)==-1]
        assert neg==sorted([j for q in seeds for j in (q,q*q)]+[k*k])
        for q in seeds:
            assert n%(q*q)==0 and q*q%9==1
            for d in divisors(n//(q*q)):
                # For d=1 omit R_1, which is not a discriminant factor.
                m=prod(atom(d*q**j,p) for j in (1,2))%p
                assert m==1
        whole=(pow(2,n,p)+1)*pow(3,-1,p)%p
        assert whole==14 and prod(atom(d,p) for d in D)%p==whole
        out.append((n,e,len(D),len(neg),neg))
    return out


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,default=8000)
    args=parser.parse_args()
    start=time.monotonic()
    fixtures=[(1,151,4,40243),(1,151,4,40357),(1,1399,4,3676651),
              (1,7951,3,1349993),(2,25367,6,30470573145037),(3,229,5,1374855),(3,653,5,20551901),
              (5,109,4,21215),(7,107,4,20641)]
    assert isprime(40357) and isprime(1349993) and isprime(30470573145037)
    assert q3(29**2) and isprime((29**2+1)//2)
    assert q3(25) and isprime((25+1)//2) and isprime((25+3)//4)
    print("Inert exact probes:",[inert_probe(*f) for f in fixtures],flush=True)
    cubes=[(s,divisor_pair_probes(s)) for _,_,_,s in fixtures[:4]]
    for (_,p,e,s),(_,(_,hits)) in zip(fixtures[:4],cubes):
        assert (p,e,order_table(p)[2]) in hits
    print("Pointwise divisor-pair recovery:",cubes,flush=True)
    print("Inert shifted scan:",scan_bound(args.limit),flush=True)
    print("Depth-two affine controls:",[affine_controls(70,L) for L in (2,5,10,30)],flush=True)
    print("Actual paired Band-2 cancellations:",grouped_p19(),flush=True)
    # Synthetic two-orbit test, not the actual K3: invert order 5, fix order 3.
    p=31
    synthetic=P((X-2)*(X-5),p)
    assert pow(2,49,p)==pow(2,-1,p) and pow(5,49,p)==5
    assert geom_norm(49,synthetic)==15 and euler(15,p)==-1
    print("seconds, peak RSS KiB:", time.monotonic()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
