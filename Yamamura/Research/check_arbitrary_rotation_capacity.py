#!/usr/bin/env python3
"""Exact finite-field check of divided-difference rotation capacity."""
from random import Random
import math


def trim(a):
    while len(a)>1 and a[-1]==0:
        a.pop()
    return a


def add(a,b,p):
    return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))])


def scale(a,c,p):
    return trim([x*c%p for x in a])


def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return trim(c)


def derivative(a,p):
    return trim([i*a[i]%p for i in range(1,len(a))] or [0])


def ev(a,x,p):
    y=0
    for c in reversed(a):
        y=(y*x+c)%p
    return y


def harmonic(n,p,alpha=1):
    return [1]+[pow(i,-1,p)*pow(alpha,-i,p)%p for i in range(1,n+1)]


def roots(n,p):
    return [x for x in range(1,p) if pow(x,n,p)==1]


def test(n,p,alphas):
    k=len(alphas)
    fs=[harmonic(n,p,a) for a in alphas]
    t=[0]; den=[1]
    for a,f in zip(alphas,fs):
        w=[1]; c=1
        for b in alphas:
            if a!=b:
                w=mul(w,[-a%p,1],p)
                c=c*(a-b)%p
        t=add(t,scale(mul(w,f,p),pow(c,-1,p),p),p)
        den=mul(den,[-a%p,1],p)
    assert len(t)==n+1
    ds=[t]
    for _ in range(k+1): ds.append(derivative(ds[-1],p))
    assert mul(ds[k],den,p)==scale([p-1]+[0]*(n-1)+[1],math.factorial(k-1),p)
    common=0
    for y in roots(n,p):
        if y in alphas:continue
        yes=all(ev(f,y,p)==0 for f in fs)
        mult=all(ev(ds[j],y,p)==0 for j in range(k+1))
        assert yes==mult,(n,p,alphas,y)
        if yes:
            assert ev(ds[k+1],y,p)!=0
            common+=1
    assert (k+1)*common<=n
    return common


def main():
    rng=Random(1209); cases=positive=0
    for n,p in [(5,11),(7,29),(9,19),(15,31),(21,43),(25,31),(25,101),(25,151),(49,197),(49,491),(81,163),(99,199),(441,883)]:
        rs=roots(n,p)
        sizes=list(range(1,min(7,len(rs))+1))
        for k in sizes:
            for _ in range(6 if n<100 else 1):
                positive+=test(n,p,rng.sample(rs,k));cases+=1
        sing=[x for x in rs if x!=1 and ev(harmonic(n,p),x,p)==0]
        if sing:
            a=[pow(x,-1,p) for x in sing[:min(7,len(sing))]]
            cnt=test(n,p,a); assert cnt>=1
            positive+=cnt;cases+=1
            print('actual common-root control',n,p,'singular',sing,'shifts',a,'count',cnt)
    # Strictness only for the root-count relaxation, not an actual singular set.
    n,p=49,197
    z=next(x for x in roots(n,p) if pow(x,7,p)!=1)
    S={pow(z,i,p) for i in range(1,23)}
    assert len(S)==22 and sum(pow(x,7,p)==1 for x in S)==3
    assert 2*len(S)<=n
    assert (p-1)%n==0
    overlap=len(S & {z*x%p for x in S})
    assert overlap==21 and 3*overlap>n
    print('strict relaxation control: n=49,p=197, |S|=22, overlap=21, both conductor counts odd')
    print('PASS',cases,'polynomial identities and exact multiplicity comparisons;',positive,'actual common roots counted')


if __name__=='__main__': main()
