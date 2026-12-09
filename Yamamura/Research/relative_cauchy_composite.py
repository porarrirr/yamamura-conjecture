"""Exact arithmetic checks for composite cyclotomic support. Requires SymPy."""
from functools import lru_cache
from math import gcd, prod
from sympy import divisors, factorint, isprime, n_order, primerange, cyclotomic_poly, Poly, Symbol
X=Symbol('X')
@lru_cache(None)
def phi(d):
    return tuple(map(int,reversed(Poly(cyclotomic_poly(d,X),X).all_coeffs())))
def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def rem(a,b,p):
    a=trim(list(a));b=trim(list(b));inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]*inv%p
        for i,t in enumerate(b):a[i+k]=(a[i+k]-c*t)%p
        trim(a)
    return a
def gd(a,b,p):
    a=trim([x%p for x in a]);b=trim([x%p for x in b])
    while b:a,b=b,rem(a,b,p)
    return len(a)-1
def mulmod(a,b,H,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return rem(c,H,p)
def power_x(d,H,p):
    a=[1];b=[0,1]
    while d:
        if d&1:a=mulmod(a,b,H,p)
        d//=2
        if d:b=mulmod(b,b,H,p)
    return a
def primitive_gcd(d,H,p):
    # Inclusion-exclusion of root sets; p does not divide d.
    qs=list(factorint(d));ans=0
    for mask in range(1<<len(qs)):
        k=prod(q for i,q in enumerate(qs) if (mask>>i)&1)
        a=power_x(d//k,H,p)
        if not a:a=[0]
        a[0]=(a[0]-1)%p
        ans+=(-1)**mask.bit_count()*gd(a,H,p)
    return ans
def params(d,p):
    f=int(n_order(p,prod(factorint(d))))
    D=d//gcd(d,pow(p,f,d)-1)
    assert int(n_order(p,d))==f*D
    assert int(n_order(p,d//D))==f
    return f,D
def leading(n,p):
    while n>=p:n//=p
    return n
def small_bound(m,f,D):
    if f<2:return True
    return m>=D*(D+f-1)+1

def audit(limit=301):
    count=excluded=old_eligible=hits=0;large_count=large_hits=0
    for n in range(3,limit+1,2):
        for p in primerange(2,n+1):
            m=leading(n,p);H=[0]+[pow(j,-1,p) for j in range(1,m+1)]
            for d in divisors(n):
                if d==1 or d%p==0:continue
                f,D=params(d,p)
                if D==1:continue
                count+=1;bad=not small_bound(m,f,D)
                excluded+=bad;old_eligible+=bad and f*D<=m-1
                hit=gd(phi(d),H,p)>0;hits+=hit
                if hit:assert not bad,(n,d,p,m,f,D)
        if n<=101:
            for p in primerange(n+1,n+70):
                F=[1]+[pow(j,-1,p) for j in range(1,n+1)]
                for d in divisors(n):
                    if d==1:continue
                    f,D=params(d,p)
                    if D==1:continue
                    large_count+=1;hit=gd(phi(d),F,p)>0;large_hits+=hit
                    if hit:assert n//D>=max(D+1,D+f-1)
    print('small:',count, 'hits:',hits,'excluded:',excluded,'old degree eligible:',old_eligible)
    print('large:',large_count,'hits:',large_hits)

def examples():
    for n,d,p in [(45125,45125,251),(38074045953889,13680936383,78017)]:
        assert n%d==0 and isprime(p) and gcd(p,d)==1
        f,D=params(d,p);m=leading(n,p)
        assert f*D<=m-1 and f%2 and not small_bound(m,f,D)
        if m<200:
            H=[0]+[pow(j,-1,p) for j in range(1,m+1)]
            assert primitive_gcd(d,H,p)==0
        print('small strict',n,d,p,m,f,D,D*(D+f-1)+1)
    for n,p in [(2380691,2389297),(12528119,12528863)]:
        assert isprime(p) and p>n
        f,D=params(n,p);h=n//D
        assert D<h<D+f-1
        print('large strict',n,p,f,D,h,D+f-1)
if __name__=='__main__':
    audit();examples()
