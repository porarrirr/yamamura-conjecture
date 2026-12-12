from argparse import ArgumentParser
from time import monotonic
from math import isqrt
from sympy import isprime,primitive_root
from flint import nmod_poly

def coeffs(n,p):
    v=[0]*(n+1)
    v[1]=1
    for k in range(2,n+1):
        v[k]=-(p//k)*v[p%k]%p
    return [1+v[n],*v[1:n]]

def grid(q,p):
    n=q*q
    for a in range(2,p):
        x=pow(a,(p-1)//n,p)
        if pow(x,q,p)!=1:break
    xs=[1]*n
    for i in range(1,n):xs[i]=xs[i-1]*x%p
    half=(n+1)//2
    squares=[i*i*half%n for i in range(n)]
    v=coeffs(n,p)
    B=nmod_poly([v[i]*xs[j]%p for i,j in enumerate(squares)],p)
    C=nmod_poly([xs[-j%n] for j in squares],p)
    D=B*C
    return [(j,xs[j]) for j in range(1,n) if D[j]+D[j+n]==0]

def lift(n,p,x):
    m=p*p
    y=(x-p*((pow(x,n,m)-1)//p)*pow(n*pow(x,n-1,p),-1,p))%m
    assert pow(y,n,m)==1 and y%p==x
    F=pow(n,-1,m)
    for k in range(n-1,0,-1):
        F=(F*y+pow(k,-1,m))%m
    # Starting with coefficient 1/n at x^n gives the actual F_n.
    F=(F*y+1)%m
    assert F%p==0
    return y,F//p

def progression(q,bound):
    stride=4*q*q
    first=2*q*q+1
    if bound<first:return []
    kmax=(bound-first)//stride
    top=isqrt(bound)
    prime=bytearray(b"\1")*(top+1)
    prime[:2]=b"\0\0"
    for r in range(2,isqrt(top)+1):
        if prime[r]:prime[r*r:top+1:r]=b"\0"*((top-r*r)//r+1)
    seen=bytearray(b"\1")*(kmax+1)
    for r in range(2,top+1):
        if not prime[r] or stride%r==0:continue
        k=(-first*pow(stride,-1,r))%r
        seen[k:kmax+1:r]=b"\0"*((kmax-k)//r+1)
        if r>=first and (r-first)%stride==0:
            seen[(r-first)//stride]=1
    values=[first+stride*k for k in range(kmax+1) if seen[k]]
    assert values==[p for p in range(first,bound+1,stride) if isprime(p)]
    return values

def run(q,bound):
    t=monotonic()
    n=q*q
    count=0
    contacts=[]
    for p in progression(q,bound):
        count+=1
        xs=grid(q,p)
        if xs:
            A=nmod_poly([1+pow(n,-1,p)]+[pow(i,-1,p) for i in range(1,n)],p)
            P=nmod_poly([1]*n,p)
            B=P.gcd(A)
            assert B.degree()==len(xs)
            for j,x in xs:
                assert B(x)==0
            values=[(j,x,*lift(n,p,x)) for j,x in xs]
            contacts.append((p,values))
            print('contact',q,p,values,round(monotonic()-t,3),flush=True)
        if count%500==0: print('progress',q,p,count,round(monotonic()-t,3),flush=True)
    print('done',q,bound,count,round(monotonic()-t,3),flush=True)
    if q==83 and bound==10**10:
        assert count==33577 and contacts==[(978239,[(1825,469002,69951405175,803435)])]
    return contacts

def full_word():
    q=83
    n=q*q
    p=978239
    y=469002
    order=n-q
    m=order//2
    g=int(primitive_root(n))
    assert g==2 and pow(g,m,n)==n-1
    assert pow(y,n,p)==1 and pow(y,q,p)!=1
    assert lift(n,p,y)==(69951405175,803435)
    a=[]
    x=y
    for _ in range(m):
        s=pow(1+x,(p-1)//2,p)
        assert s in (1,p-1)
        assert s==pow(1+pow(x,-1,p),(p-1)//2,p)
        a.append(int(s==p-1))
        x=pow(x,g,p)
    assert x==pow(y,-1,p) and sum(a)==1707
    f=nmod_poly(a,2)
    Z=nmod_poly([1]+[0]*(m-1)+[1],2)
    gcd,V,_=f.xgcd(Z)
    assert str(gcd)=="1" and f*V%Z==1
    assert sum(int(i%2==1 and i%q!=0) for i in range(1,(n+1)//2))==1701
    assert p%27556==13779
    for w in (978239,112965823,7037733511,9815708983):
        ks=grid(q,w)
        F=nmod_poly([1+pow(n,-1,w)]+[pow(i,-1,w) for i in range(1,n)],w)
        C=nmod_poly([1]*n,w).gcd(F)
        assert len(ks)==C.degree() and all(C(x)==0 for _,x in ks)
    print("actual 3403-bit circular probe",p,sum(a),"gcd 1; cyclic inverse and DFT controls PASS",flush=True)

if __name__=='__main__':
    a=ArgumentParser()
    a.add_argument('--q',type=int,default=83)
    a.add_argument('--cap',type=int,default=10**10)
    a.add_argument("--unit-only",action="store_true")
    a.add_argument("--sieve-only",action="store_true")
    p=a.parse_args()
    if p.q==83:full_word()
    if p.sieve_only:print("progression verified",p.q,p.cap,len(progression(p.q,p.cap)))
    elif not p.unit_only:run(p.q,p.cap)
