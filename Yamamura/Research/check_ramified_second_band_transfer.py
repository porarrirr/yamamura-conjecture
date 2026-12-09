"""Exact replay of shallow ramified cofactor transfer; standard library only."""
from functools import lru_cache
from math import isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def hfloor(d,p):
    h,Q=0,1
    while Q*p<=d: h,Q=h+1,Q*p
    return h,Q


def val(z,p):
    assert z
    v=0
    while z%p==0: v+=1; z//=p
    return v


@lru_cache(None)
def prefix(p,K,j):
    M=p**K; z=pow(-2,p**(K-1),M); out=[0]
    assert pow(z,p,M)==z
    for u in range(1,3*p**j+1):
        out.append((out[-1]+(pow(z,u,M)*pow(u,-1,M) if u%p else 0))%M)
    return out


def sparse(p,d,K):
    h,Q=hfloor(d,p)
    assert 2*Q<=d<3*Q
    return sum(p**j*prefix(p,K-j,j)[d//(Q//p**j)]
               for j in range(min(h,K-1)+1))%p**K


def direct(p,d,K):
    h,_=hfloor(d,p); M=p**K; z=pow(-2,p**(K-1),M)
    order=next(i for i in range(1,p) if pow(z,i,M)==1)
    powers=[pow(z,i,M) for i in range(order)]
    inv=[pow(i,-1,M) if i%p else 0 for i in range(M)]
    total=0
    for k in range(1,d+1):
        u=k; j=h
        while u%p==0: u//=p; j-=1
        if j<K: total+=p**j*powers[k%order]*inv[u%M]
    return total%M


def fiber_check(p,d,a):
    # Independently expand p^e F_n(zX)-B_d(z) modulo X^(p^a)-1.
    # All coefficients vanish mod p^(h+1); sum vanishes mod p^(h+2).
    h,_=hfloor(d,p); n=d*p**a; e=h+a; K=h+2; M=p**K
    z=pow(-2,p**(K-1),M); order=next(i for i in range(1,p) if pow(z,i,M)==1)
    powers=[pow(z,i,M) for i in range(order)]
    coeff=[0]*(p**a); coeff[0]=p**e%M
    for k in range(1,n+1):
        u=k; j=e
        while u%p==0: u//=p; j-=1
        if j<K: coeff[k%len(coeff)]=(coeff[k%len(coeff)]+p**j*powers[k%order]*pow(u,-1,M))%M
    b=direct(p,d,K); coeff[0]=(coeff[0]-b)%M
    assert all(c%p**(h+1)==0 for c in coeff)
    assert sum(coeff)%M==0
    return n


def main():
    seeds=[(11,5,1,9724),(11,205,2,4356),(11,1975,3,9317),
           (19,27,1,74670),(19,2439,2,50901),(19,49275,3,61731),
           (43,63,1,70004)]
    for p,s,t,r in seeds:
        d=s*s; h,Q=hfloor(d,p); assert prime(p) and s%2 and s%p
        assert pow(-2,d,p)==1 and 2*Q<=d<3*Q
        assert sparse(p,d,4)==r and val(r,p)==t<=h+1
        # Independent direct coefficient evaluation where reasonably sized.
        if d<=4_000_000: assert direct(p,d,4)==r
        b=r//p**t%p
        u=6*b%p
        assert t%2 or pow(u,(p-1)//2,p)==p-1
        print('seed',p,s,d,h,'residue',r,'valuation',t,'unit class',u)
    count=0
    for p in (11,19,43):
        for s in range(3,301,2):
            d=s*s; h,Q=hfloor(d,p)
            if s%p and 2*Q<=d<3*Q and pow(-2,d,p)==1:
                assert sparse(p,d,3)==direct(p,d,3)
                count+=1
    print('independent small coefficient controls',count)
    for p,d,a in [(11,25,2),(11,25,3),(19,729,2)]:
        print('full coefficient fiber control',p,d,a,fiber_check(p,d,a))
    # First-digit formula (ramified; the constant term vanishes mod p^2).
    count=0
    for p in (11,19,43):
        for r in range(p):
            d=2*p*p+r*p+1; C=(3*((3**(p-1)-1)//p)+4*sum(pow(-2,j,p)*pow(j,-1,p) for j in range(1,r+1)))%p
            assert sparse(p,d,2)==p*C
            count+=1
    print('first-digit controls',count)
    # Independently evaluate the nonsingular tame product by synthetic division.
    count=0
    for p in (11,19,43):
        for d in range(3,1000,2):
            if d%p==0 or pow(-2,d,p)!=1: continue
            # G_d/(X+2), descending coefficients.
            q=[1]
            for _ in range(d-2): q.append((1-2*q[-1])%p)
            assert (1-2*q[-1])%p==0
            at=0
            for c in q: at=(-2*at+c)%p
            product=(-at*pow(-2,-1,p)*pow(2,-(d-2),p))%p
            assert product==d*pow(3*pow(2,d,p),-1,p)%p
            count+=1
    print('nonsingular product controls',count)

if __name__=='__main__': main()
