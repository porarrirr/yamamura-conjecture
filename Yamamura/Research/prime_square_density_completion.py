"""Complete finite coverage using the primary sieve, fallback and square cases.
Square local resultant criterion from draft PR #2; independent Python arithmetic.
"""
from math import isqrt
from bisect import bisect_right
from prime_square_density_sieve import primes_upto, witness


def trim(a):
    while a and a[-1]==0:a.pop()
    return a


def rem(a,b,p):
    a=a[:]; iv=pow(b[-1],-1,p)
    for i in range(len(a)-1,len(b)-2,-1):
        c=a[i]*iv%p
        if c:
            j0=i-len(b)+1
            for j,v in enumerate(b):a[j0+j]=(a[j0+j]-c*v)%p
    return trim(a)


def resultant(a,b,p):
    u=1
    while b:
        m,n=len(a)-1,len(b)-1
        if n==0:return u*pow(b[0],m,p)%p
        c=rem(a,b,p)
        if not c:return 0
        u=u*(-1 if m*n%2 else 1)*pow(b[-1],m-len(c)+1,p)%p
        a,b=b,c
    return 0


def mul(a,b,h,p):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]=(c[i+j]+u*v)%p
    return rem(c,h,p)


def add(a,b,p):
    c=a[:]+[0]*max(0,len(b)-len(a))
    for j,v in enumerate(b):c[j]=(c[j]+v)%p
    return trim(c)


def geom(n,h,p):
    if n==0:return [1],[]
    v,g=geom(n//2,h,p)
    vv=mul(v,v,h,p); gg=add(g,mul(v,g,h,p),p)
    if n%2:return mul(vv,[0,1],h,p),add(gg,vv,p)
    return vv,gg


def square_witness(n,p):
    q=1
    while q*p<=n:q*=p
    d=n
    while d%p==0:d//=p
    h=[int(q==1)]+[pow(j,-1,p) for j in range(1,n//q+1)]
    if d!=n and sum(h)%p==0:return False
    if d==1:return False
    g=geom(d,h,p)[1]
    if not g:return False
    r=pow(h[-1],d-len(g),p)*resultant(h,g,p)%p
    return pow(r,(p-1)//2,p)==p-1


def check():
    from sympy import Poly,Symbol,GF
    x=Symbol('x');count=0
    for t in range(3,16,2):
        n=t*t
        for p in primes_upto(73):
            q=1
            while q*p<=n:q*=p
            coeff={(0,):q%p}
            for k in range(1,n+1):
                v=k;z=q
                while v%p==0:v//=p;z//=p
                coeff[k,]=z*pow(v,-1,p)%p
            G=Poly.from_list([1]*n,x,domain=GF(p))
            A=Poly.from_dict(coeff,x,domain=GF(p))
            r=int(G.resultant(A))%p
            assert (pow(r,(p-1)//2,p)==p-1)==square_witness(n,p),(n,p,r)
            count+=1
    print('independent full degree square checks',count)


def complete(limit):
    ps=primes_upto(isqrt(limit))
    misses=[];n0=5;primary=0
    while n0<=limit:
        hi=min(limit,4*n0//3)
        band=[p for p in ps if p*p<=n0 and 2*p*p>hi]
        for n in range(n0+(1-n0)%4,hi+1,4):
            if isqrt(n)**2==n:continue
            if any(witness(n,p) for p in band):primary+=1
            else:misses.append(n)
        n0=hi+1
    ps=primes_upto(max(misses,default=2))
    fallback=[];unresolved=[];largest=(0,0)
    for n in misses:
        for p in ps[bisect_right(ps,n//2):bisect_right(ps,n)]:
            if p==n or pow(n%p,(p-1)//2,p)==p-1:
                fallback.append(n)
                if p>largest[1]:largest=(n,p)
                break
        else:unresolved.append(n)
    ps=primes_upto(997);hist={};missing_squares=[]
    for t in range(3,isqrt(limit)+1,2):
        n=t*t
        for p in ps:
            if square_witness(n,p):
                hist[p]=hist.get(p,0)+1;break
        else:missing_squares.append(n)
    print(dict(limit=limit,primary=primary,fallback=len(fallback),
               largest_fallback=largest,unresolved_nonsquares=unresolved,
               square_covered=sum(hist.values()),largest_square_prime=max(hist,default=0),
               unresolved_squares=missing_squares))
    assert primary+len(fallback)+len(unresolved)+sum(hist.values())+len(missing_squares)==max(0,(limit-1)//4)


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,default=10_000_000)
    ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    if args.check:check()
    else:complete(args.limit)
