from itertools import product
from math import gcd
from collections import defaultdict


def check_identity():
    count=0
    for p in (2,3,5,7,11):
        for a,b,c,d in product(range(p), repeat=4):
            t,u=a+b,c+d
            x,y=a*b,c*d
            dt,dx=t-u,x-y
            C=(a-c)*(a-d)*(b-c)*(b-d)
            assert C == dx*dx-t*dt*dx+x*dt*dt
            H=(a*d-c*b)*(a*c-d*b)
            assert H == y*t*t-x*u*u == x*dt*(t+u)-dx*t*t
            assert not (dx%p==0 and C%p==0) or H%p==0
            assert ((dx%p==0 and C%p==0) ==
                    (dx%p==0 and (x%p==0 or dt%p==0)))
            count+=1
    return count


def mod_values(n,p,D):
    assert (p-1)%D==0 and gcd(n,p)==1
    z=next(a for a in range(2,p) if pow(a,D,p)==1 and all(pow(a,D//j,p)!=1 for j in range(2,D+1) if D%j==0 and all(j%k for k in range(2,int(j**.5)+1))))
    q=1
    while q*p<=n: q*=p
    m=n//q
    # A=L F_n, divided by the common p-unit L/q. For p>n use F_n.
    coeff=[int(q==1)]+[pow(i,-1,p) for i in range(1,m+1)]
    out={}
    for i in range(1,D):
        x=pow(z,i*q,p); v=0
        for c in reversed(coeff):v=(v*x+c)%p
        out[i]=v
    return {d:[(out[i],out[D-i]) for i in range(1,D//2+1) if D//gcd(D,i)==d] for d in range(2,D+1) if D%d==0}


def counts(A,B,p):
    r=c=s=z=t=0
    for (a,b),(u,v) in product(A,B):
        X,Y=a*b%p,u*v%p
        R=X==Y; C=bool({a,b}&{u,v}); Z=X==Y==0; T=(a+b-u-v)%p==0
        assert (R and C)==(Z or (R and T))
        r+=R;c+=C;s+=R and C;z+=Z;t+=R and T
    return r,c,s,z,t


def main():
    print('algebra controls:',check_identity())
    for p in (5,7,11,13,17,19):
        a,b,c,d=1,2,1+p,2-2*p
        D=a*b-c*d; E=a+b-c-d; T=a+b; B=a*b
        C=(a-c)*(a-d)*(b-c)*(b-d); H=(a*d-c*b)*(a*c-d*b)
        def val(x):
            if not x: return float('inf')
            v=0
            while x%p==0: x//=p; v+=1
            return v
        assert min(val(D),val(C))==2
        assert min(val(D),val(C),val(H))==1
        assert min(val(D),val(C),val(H))==min(val(D),val(B)+val(E)+min(val(E),val(T)))
    for n,p,d,e,expected in [(841,10093,29,841,(1,4,0,0,0)),(841,33641,29,841,(1,1,0,0,0)),(441,883,7,441,(1,1,0,0,0)),(441,883,21,49,(1,1,0,0,0)),(441,883,49,441,(6,9,0,0,0)),(1521,9127,39,507,(1,2,0,0,0)),(1521,9127,117,1521,(2,9,0,0,0)),(3579**2,19,3,9,None)]:
        D=d*e//gcd(d,e)
        a=mod_values(n,p,D); row=counts(a[d],a[e],p)
        if expected is not None: assert row==expected,(n,p,d,e,row)
        else: assert row[3]>0
        print(n,p,d,e,row)


if __name__=='__main__':main()
