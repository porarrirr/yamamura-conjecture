#!/usr/bin/env python3
"""Independent finite graph checks for sparse maximal-ratio profiles."""
from math import gcd, prod


def qfactors(d):
    k=3
    while k*k<=d:
        if d%k==0:
            e=0
            while d%k==0:
                d//=k
                e+=1
            yield k,e
        k+=2
    if d>1:
        yield d,1


def units(d):
    return {a for a in range(1,d) if gcd(a,d)==1}


def components(d):
    group=units(d)
    steps={t for t in group if t!=d-1 and gcd(t-1,d)==1}
    assert all(pow(t,-1,d) in steps for t in steps)
    joined=[]
    while group:
        s=group.pop()
        found={s}
        queue=[s]
        while queue:
            a=queue.pop()
            for t in steps:
                b=a*t%d
                assert (a+b)%d and gcd(a-b,d)==1
                if b in group:
                    found.add(b)
                    queue.append(b)
                    group.remove(b)
        joined.append(found)
    return joined,steps


def bridges(u):
    d,e=3*u,9*u
    upper=units(e)
    for a in units(d):
        assert any(gcd(b-3*a,e)==1 and (b+3*a)%e != 0 for b in upper)
    assert len(components(e)[0])==1


if __name__=="__main__":
    disconnected={}
    checked=0
    for d in range(3,502,2):
        comp,T=components(d)
        if len(comp)>1:
            disconnected[d]=sorted(map(len,comp))
        lower=prod((3**(a-1) if q==3 else q**(a-1)*(q-3))
                   for q,a in qfactors(d))
        if lower>=3:
            assert T and len(comp)==1
        else:
            assert d in (3,5,15)
        checked+=1
    assert disconnected=={3:[1,1],15:[4,4]}
    bs=[u for u in range(1,56,2) if u%3 and all(e==1 for _,e in qfactors(u))]
    for u in bs:
        bridges(u)
    print(f"{checked} odd conductors; exceptional components {disconnected}; "
          f"{len(bs)} canonical bridge controls")
