from collections import Counter
from sympy import isprime, primerange, Poly, Symbol
from math import isqrt

def value(a,t):
    v=0
    for c in reversed(a): v=v*t+c
    return v

def chi(a,p):
    z=pow(a%p,(p-1)//2,p)
    return -1 if z==p-1 else z

def witness_prime(r):
    # Search only a finite prefix; skipped r are not failures.
    for k in range(2,20000,4):
        p=k*r+1
        if isprime(p) and pow(-2,r,p)==1:
            return p
    return None

def main():
    polys=[(1,4),(1,0,4),(1,4,4),(1,0,0,4),(1,4,0,0,4),
           (1,0,4,0,4,0,4),(1,0,2,0,1),(0,0,1),(0,0,0,0,1),
           (1,2,1),(5,-6,1),(1,0,0,0,0,0,0,0,1)]
    checks=0; reciprocal=0; direct=0; singular=0; negative=0
    x=Symbol('x')
    for r in primerange(5,1200):
        if r%4!=1: continue
        p=witness_prime(r)
        if p is None: continue
        assert p%4==3 and p%r==1 and pow(-2,r,p)==1 and (-2)%p!=1
        for a in polys:
            d=len(a)-1
            if (r-1)%(4*d) or a[-1]%r==0: continue
            vals=[value(a,t)%r for t in range(r)]
            cnt=Counter(vals)
            chars={v:chi((1-pow(-2,v,p))*pow(3,-1,p),p) for v in cnt}
            pos=sum(cnt[v] for v in cnt if chars[v]==1)
            neg=sum(cnt[v] for v in cnt if chars[v]==-1)
            N=sum(cnt[v]*cnt.get(-v%r,0) for v in cnt if v)
            for v in cnt:
                if v and (-v)%r in cnt:
                    assert chars[v]==-chars[-v%r]; reciprocal+=1
            assert 2*d*min(pos,neg)>=N
            lower=r-(d-1)*(d-2)*(isqrt(r)+1)-2*d*d
            assert N>=lower, (a,r,p,N,lower)
            checks+=1
            if p>100: continue
            for t in range(1,25):
                n=value(a,t)
                if not (1<n<=450 and n%4==1 and n%p): continue
                q=1
                while q*p<=n: q*=p
                if q==1 or not 2*q<=n<3*q: continue
                coeff=[0]*(n+1); coeff[0]=q%p
                for k in range(1,n+1):
                    j=k; pv=1
                    while j%p==0: j//=p; pv*=p
                    coeff[k]=(q//pv)*pow(j,-1,p)%p
                G=Poly.from_list([1]*n,x,modulus=p)
                A=Poly.from_list(coeff[::-1],x,modulus=p)
                actual=int(G.resultant(A))%p
                predicted=pow(2,-(n-1),p)*(1-pow(-2,n,p))*pow(3,-1,p)%p
                assert actual==predicted,(n,p,actual,predicted)
                assert chi(n*actual,p)==chi(n,p)*chi((1-pow(-2,n%r,p))*pow(3,-1,p),p)
                direct+=1; singular+=actual==0; negative+=chi(n*actual,p)==-1
    print(f'polynomial/prime pairs={checks}, reciprocal checks={reciprocal}, full resultant checks={direct}, singular={singular}, nonsquare={negative}')

if __name__=='__main__':
    main()
