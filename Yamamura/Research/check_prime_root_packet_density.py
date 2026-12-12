"""Exact reduced-class, CRT-histogram and actual packet-resultant controls."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from time import monotonic
import resource

import sympy as sp

FORBIDDEN = (2, 3, 5, 7)
PANELS = {
    17: (81899, 86939, 89459, 91139),
    18: (159179, 165059, 169259, 170099, 172619),
    19: (316259, 327179, 340619, 344819, 345659),
    20: (632939, 637139, 640499, 643859, 648059),
    21: (1260419, 1262939, 1270499, 1283099, 1283939),
}


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def sign(x, p):
    v = pow(x % p, (p-1)//2, p)
    assert v in (1, p-1)
    return int(v == p-1)


def geom(n, p):
    return (pow(-2, n, p)-1)*pow(-3, -1, p) % p


def geom_binary(n, p):
    """Independent divide-and-conquer power/sum, no division by -3."""
    a, b = 1, 0
    for k in bin(n)[2:]:
        a, b = a*a % p, b*(1+a) % p
        if k == "1":
            a, b = -2*a % p, (b+a) % p
    return b


def row(s, p):
    a, j = (geom(m, p) for m in (s,s*s))
    assert a == geom_binary(s,p) and j == geom_binary(s*s,p)
    return sign(a,p), sign(j,p)


def order(p):
    d = int(sp.n_order(-2,p))
    assert (p-1)//2 % d == 0 and pow(-2,d,p) == 1
    fs = sp.factorint(d)
    assert prod(ell**j for ell,j in fs.items()) == d
    assert all(prime(ell) and ell%4 == 1 and pow(-2,d//ell,p) != 1 for ell in fs)
    return d


def crt_histogram(ps):
    periods = [order(p) for p in ps]
    D = prod(periods)
    assert all(gcd(a,b)==1 for a,b in combinations(periods,2))
    tables = []
    for p,d in zip(ps,periods,strict=True):
        tbl = {u:row(u,p) for u in range(d) if gcd(u,d)==1}
        c = next(i for i in range(1,d) if (i*i+1)%d==0)
        for u,(a,j) in tbl.items():
            assert tbl[-u%d] == (1-a,j)
            assert tbl[c*u%d][1] == 1-j
        local = Counter(tbl.values())
        assert len(local) == 4 and set(local.values())=={len(tbl)//4}
        tables.append(tbl)
    hist = Counter()
    for k in range(D):
        if gcd(k,D) != 1:
            continue
        hist[tuple(t[k%d] for t,d in zip(tables,periods,strict=True))] += 1
    r = len(ps)
    phi = sum(hist.values())
    assert len(hist)==4**r and set(hist.values())=={phi//4**r}
    ranks = Counter()
    no_full = 0
    for rows,m in hist.items():
        ranks[min(2,len(set(rows)-{(0,0)}))] += m
        if not any(j for _,j in rows):
            no_full += m
    uniform = phi//4**r
    assert no_full==uniform*2**r
    assert (ranks[0],ranks[1],ranks[2]) == (
        uniform, uniform*3*(2**r-1), uniform*(2**r-1)*(2**r-2))
    return D,phi,len(hist),no_full,dict(ranks)


def band(n,p):
    e,M = 0,1
    while p*M <= n:
        e,M=e+1,p*M
    return e,n//M


def scaled_original(s, p, m):
    """Fold every original scaled coefficient at X^m=1; exact dense resultant."""
    from sympy.polys.galoistools import gf_rem
    from sympy.polys.domains import ZZ
    n=s*s
    e,b=band(n,p)
    assert b==2 and n%p
    coeff=[0]*m
    coeff[0]=pow(p,e,p)
    for j in range(1,n+1):
        w,a=j,0
        while w%p==0:
            w,a=w//p,a+1
        r=j%m
        coeff[r]=(coeff[r]+pow(p,e-a,p)*pow(w,-1,p))%p
    rev=list(reversed(coeff))
    f,g,c=[1]*m,rev[next(i for i,z in enumerate(rev) if z):],1
    while len(g)>1:
        r=gf_rem(f,g,p,ZZ)
        if not r:
            return 0
        a,b=len(f)-1,len(g)-1
        c=c*(-1)**(a*b%2)*pow(int(g[0]),a+1-len(r),p)%p
        f,g=g,r
    return c*pow(int(g[0]),len(f)-1,p)%p


def independent_source_controls():
    checked = 0
    for s in range(5,42,2):
        for p in (5,7,11,17,19,29,37,59,67,83,107):
            if s%p==0 or band(s*s,p)[1]!=2:
                continue
            for m in (s,s*s):
                assert scaled_original(s,p,m)==pow(2,1-m,p)*geom(m,p)%p
                checked += 1
    return checked


def all_block_controls():
    counts,examples={},{}
    for K,ps in PANELS.items():
        N=1<<K
        R=set()
        for p in ps:
            assert prime(p) and 3*N<=5*p and 10*p<=7*N and p%8==3
            assert all(sign(q,p)==0 for q in FORBIDDEN if q!=2)
            d=order(p)
            assert all(gcd(d,dd)==1 for dd in R)
            R.add(d)
        lo,hi=isqrt(3*N//2-1)+1,isqrt(7*N//4-1)
        z=Counter()
        for a in (1,3,5):
            for q in range((lo+a-1)//a,hi//a+1):
                if q%4!=1 or not prime(q):
                    continue
                s=a*q
                vals=[row(s,p) for p in ps]
                r=min(2,len(set(vals)-{(0,0)}))
                z["cases"] += 1
                z["entries"] += len(ps)
                z["rank"+str(r)] += 1
                if not any(y for _,y in vals):
                    z["full miss"] += 1
                    examples.setdefault(("miss",a),(K,q,s,vals))
                if (1,0) in vals and (0,1) in vals:
                    examples.setdefault(("independent",a),(K,q,s,vals))
        counts[K]=dict(z)
    assert all(("independent",a) in examples for a in (1,3,5))
    s,p=1889,1285619
    assert prime(s) and prime(p) and not any(row(s,u)[1] for u in PANELS[21])
    assert band(s*s,p)==(1,2) and geom(s*s,p)==11518 and sign(11518,p)==1
    return counts,examples


def rough_conflict_controls():
    controls = []
    for x in (30000, 200000, 1100000):
        y = int(sp.integer_nthroot(x**10,11)[0])
        for B in (5,17,37):
            ps=[]
            for p in range(x+1+(419-(x+1))%840,x+y+1,840):
                if not prime(p):
                    continue
                m=(p-1)//2
                fs=sp.factorint(m)
                if all(ell%4==1 and ell>B for ell in fs):
                    ps.append(p)
            if not ps:
                continue
            adj={p:{q for q in ps if q!=p and gcd((p-1)//2,(q-1)//2)>1} for p in ps}
            M=len(ps)
            twoE=sum(map(len,adj.values()))
            expected=sum(Fraction(1,1+len(a)) for a in adj.values())
            assert expected>=Fraction(M*M,M+twoE)
            left=set(ps)
            chosen=[]
            while left:
                p=min(left,key=lambda u:(len(left&adj[u]),u))
                chosen.append(p)
                left -= adj[p]|{p}
            assert all(q not in adj[p] for p,q in combinations(chosen,2))
            controls.append((x,B,M,twoE//2,len(chosen)))
    return controls


def main():
    t=monotonic()
    print("two complete exact CRT histograms",
          [crt_histogram(x) for x in ((11,59,107),(131,59,107))])
    print("dense scaled-source resultants",independent_source_controls())
    print("rough pool conflict controls (x,B,vertices,edges,selected)",rough_conflict_controls())
    counts,ex=all_block_controls()
    print("five block panels",counts)
    print("exact rank, failure and fixed-cofactor examples",sorted(ex.items()))
    print("full-panel miss at 1889^2, separate rescue p=1285619 residue 11518")
    print(f"{monotonic()-t:.2f} s, {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__=="__main__":
    main()
