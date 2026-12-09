#!/usr/bin/env python3
"""Independent uncompressed finite-field resultant checks."""
from math import isqrt
from square_log_density import primes

def trim(f):
    while f and not f[-1]: f.pop()
    return f

def rem(a,b,p):
    a=a[:]; inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*inv%p
        for i,v in enumerate(b): a[k+i]=(a[k+i]-c*v)%p
        trim(a)
    return a

def resultant(a,b,p):
    a=trim(a[:]);b=trim(b[:]); ans=1
    while b:
        da,db=len(a)-1,len(b)-1
        if db==0: return ans*pow(b[0],da,p)%p
        c=rem(a,b,p)
        if not c:return 0
        dc=len(c)-1
        ans=ans*pow(b[-1],da-dc,p)%p
        if da*db%2: ans=(-ans)%p
        a,b=b,c
    return 0

def normalized(n,p,q):
    A=[q%p]
    for k in range(1,n+1):
        u,v=q,k
        while v%p==0:
            u//=p;v//=p
        A.append((u%p)*pow(v,-1,p)%p)
    return A

def main():
    total=zero=negative=ramified=0
    for p,r in primes(1500):
        for s in range(3,45,2):
            n=s*s;q=1
            while q*p<=n:q*=p
            if q==1 or not 2*q<=n<3*q:continue
            a=resultant([1]*n,normalized(n,p,q),p)
            b=(pow(2,n,p)+1)*pow(3*pow(2,n-1,p)%p,-1,p)%p
            assert a==b,(p,n,a,b)
            total+=1;zero+=a==0;negative+=a!=0 and pow(a,r,p)==p-1;ramified+=n%p==0
    p,r,n,q=11,5,3025,1331
    a=resultant([1]*n,normalized(n,p,q),p)
    b=(pow(2,n,p)+1)*pow(3*pow(2,n-1,p)%p,-1,p)%p
    assert a==b
    total+=1;zero+=a==0;negative+=a!=0 and pow(a,r,p)==p-1;ramified+=1
    print('uncompressed resultant checks',total,'zero',zero,'nonresidue',negative,'p|n',ramified)
if __name__=='__main__':main()
