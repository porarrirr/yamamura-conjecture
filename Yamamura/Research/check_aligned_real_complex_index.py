from itertools import product
from math import gcd


def vp_cut(a, p, k):
    a %= p**k
    v = 0
    while v < k and a % p == 0:
        a //= p
        v += 1
    return v


def prime(p):
    return p > 1 and all(p % j for j in range(2, int(p**0.5)+1))


def values(n, p, d, k):
    # p^e F_n has the same valuations as L F_n, since L/p^e is a unit.
    assert prime(p) and (p-1) % d == 0 and n % d == 0
    mod = p**k
    e = 0
    while p**(e+1) <= n:
        e += 1
    r = next(r for r in range(2,p) if pow(r,d,p)==1 and
             all(pow(r,j,p)!=1 for j in range(1,d)))
    # Lift the primitive root of order d by Newton iteration.
    for _ in range(k):
        r = (r - (pow(r,d,mod)-1)*pow(d*pow(r,d-1,mod),-1,mod)) % mod
    assert pow(r,d,mod)==1
    c = [0]*d
    c[0] = p**e % mod
    step = p**max(0,e-k+1)
    for j in range(step,n+1,step):
        u, a = j, 0
        while u%p==0:
            u//=p; a+=1
        c[j%d] = (c[j%d]+p**(e-a)*pow(u,-1,mod))%mod
    def ev(z):
        t=0
        for a in reversed(c):
            t=(t*z+a)%mod
        return t
    return [(ev(pow(r,i,mod)),ev(pow(r,-i,mod)))
            for i in range(1,(d+1)//2) if gcd(i,d)==1]


def check(n,p,d,f,k):
    X,Y=values(n,p,d,k),values(n,p,f,k)
    v=lambda a:vp_cut(a,p,k)
    cx=cy=al=refined=bound=0
    for (a,b),(c,h) in product(X,Y):
        B=a*b; D=c*h; delta=a+b-c-h
        diffs=(a-c,a-h,b-c,b-h)
        C=diffs[0]*diffs[1]*diffs[2]*diffs[3]
        assert (C-(D-B)**2-delta*(D-B)*(a+b)-delta**2*B)%p**k==0
        u,w=v(C),v(B-D)
        t=min(u,w)
        assert t==min(w,v(B*delta**2))
        t1=min(w,v(B*delta))
        assert t>=t1>=min(v(B),v(D))
        assert (t==0)==(t1==0)
        cx+=u; cy+=w; al+=t; refined+=t1; bound+=min(v(B),v(D))
    vx=sum(v(a*b) for a,b in X); vy=sum(v(a*b) for a,b in Y)
    # For truncated root valuations the sum-of-mins inequality is still exact.
    assert al>=refined>=bound>=min(vx,vy)
    print(n,p,d,f,k,'complex/real/aligned/refined/bound',cx,cy,al,refined,bound,'norms',vx,vy)
    return cx,cy,al,vx,vy


if __name__=='__main__':
    for n,p,d,f in [(441,883,7,441),(3249,10831,361,1083),
                    (13689,17551,27,351),(841,10093,29,841)]:
        a,b,c,_,_=check(n,p,d,f,1)
        assert a>0 and b>0 and c==0
    a,b,c,x,y=check(3579**2,19,3,9,2)
    assert x==y==1 and c>=1
    for k in (1,2,3):
        check(441,883,7,441,k)
    # Synthetic strict all-depth control, not claimed to be harmonic.
    for p in (3,5,7,11,19,101):
        a,b,c,h=1,2,1+p,2*(1-p)
        D=c*h-a*b; H=a+b-c-h; B=a*b
        v=lambda x:vp_cut(x,p,4)
        assert min(v(D),v(B*H**2))==2
        assert min(v(D),v(B*H))==1
    print('PASS')
