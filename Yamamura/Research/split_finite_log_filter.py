from collections import Counter
from math import isqrt
import sys

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def generator(p):
    m=p-1; factors=[]; d=2
    while d*d<=m:
        if m%d==0:
            factors.append(d)
            while m%d==0: m//=d
        d+=1
    if m>1: factors.append(m)
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in factors))

def ell(a,p):
    pp=p*p
    t=(1-pow(a,p,pp)-pow(1-a,p,pp))%pp
    assert t%p==0
    return t//p

def critical_values(n,p):
    assert n>1 and prime(p) and (p-1)%n==0
    k=(p-1)//n; g=generator(p); h=pow(g,n,p); w=pow(g,k,p)
    subgroup=[pow(h,i,p) for i in range(k)]
    y=x=1
    for j in range(n):
        if j: yield x,(1+sum(ell(y*z%p,p) for z in subgroup))%p
        y=y*g%p; x=x*w%p

def evaluate(x,invs,m):
    v=0
    for a in reversed(invs): v=(v*x+a)%m
    return (1+v*x)%m

def certificate(n,p,check=False):
    assert n%2==1
    v=0; u=n%p; zeros=0; deep=0; pp=p*p; invs=None
    if check: invp=[pow(j,-1,p) for j in range(1,n+1)]
    for x,f in critical_values(n,p):
        if check: assert f==evaluate(x,invp,p)
        if f:
            u=u*f%p; continue
        zeros+=1
        if invs is None: invs=[pow(j,-1,pp) for j in range(1,n+1)]
        lift=evaluate(x,invs,pp)
        assert lift%p==0
        if lift==0: deep+=1; continue
        v+=1; u=u*(lift//p)%p
    u=u*(-1 if n%4==3 else 1)%p
    if deep: return 'unknown',zeros,deep,v,u
    char=1 if pow(u,(p-1)//2,p)==1 else -1
    return ('odd valuation' if v%2 else 'nonsquare unit' if char==-1 else 'local square'),zeros,deep,v,u

def main():
    checks=0
    for p in range(5,151):
        if not prime(p): continue
        for n in range(3,p,2):
            if (p-1)%n==0:
                certificate(n,p,True); checks+=1
    print('direct comparisons (n,p):',checks)
    counts=Counter(); examples={}
    for a in range(3,500,2):
        n=a*a; p=2*n+1
        if not prime(p): continue
        status,z,d,v,u=certificate(n,p)
        counts[status]+=1; examples.setdefault(status,(a,n,p,z,d,v,u))
    print('odd square roots 3..499, p=2*n+1 prime:',dict(counts))
    print('first examples (a,n,p,zeros,deep,v,unit):',examples)
    assert certificate(81,163)[:4]==('odd valuation',1,0,1)
    assert certificate(9,19)[0]=='local square'
    print(sys.version)

def independent_discriminants():
    import sympy as s
    x=s.Symbol('x'); count=0; resolved=0
    for n in range(3,22,2):
        f=1+sum(x**k/s.Integer(k) for k in range(1,n+1))
        A,B=map(int,s.discriminant(f,x).as_numer_denom())
        for p in range(n+1,151):
            if not prime(p) or (p-1)%n: continue
            st,z,d,v,u=certificate(n,p); a,b=A,B; vv=0
            while a%p==0: a//=p; vv+=1
            while b%p==0: b//=p; vv-=1
            if not d:
                assert (v,u)==(vv,a*pow(b,-1,p)%p)
                resolved+=1
            count+=1
    print('exact discriminant comparisons',count,'resolved',resolved)

if __name__=='__main__':
    if '--independent' in sys.argv: independent_discriminants()
    else: main()
