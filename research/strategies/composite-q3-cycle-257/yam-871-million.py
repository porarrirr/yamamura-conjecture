from fractions import Fraction as F
from math import lcm
from functools import lru_cache
E=4795268737191936

def nmod(M):
    return 9*pow(257,2*E,M)%M

def bounds(x):
    t=F(x-1,x+1) if isinstance(x,int) else (x-1)/(x+1)
    h=sum(2*t**(2*j+1)/(2*j+1) for j in range(40))
    return h,h+2*t**81/(81*(1-t*t))

@lru_cache(None)
def log(x):
    k=x.bit_length()-1
    a,b=bounds(2)
    c,d=bounds(F(x,1<<k))
    return (k*a+c,k*b+d)

def add(a,b):
    return (a[0]+b[0],a[1]+b[1])

def times(k,a):
    return (k*a[0],k*a[1])

def check_window(p,k,t,lo,hi):
    # lo*p^(k-t) < n < hi*p^(k-t)
    n=add(log(9),times(2*E,log(257)))
    assert add(log(lo),times(k-t,log(p)))[1] < n[0]
    assert n[1] < add(log(hi),times(k-t,log(p)))[0]
    print(p,k,lo,hi)

def chi(x,p):
    return (pow(x,(p-1)//2,p)+1)%p-1

def det(mat,p):
    a=[row[:] for row in mat]
    d=len(mat)
    v=1
    for j in range(d):
        i=next((i for i in range(j,d) if a[i][j]%p),None)
        if i is None: return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            v=-v
        v=v*a[j][j]%p
        for i in range(j+1,d):
            w=a[i][j]*pow(a[j][j],-1,p)%p
            a[i]=[(x-w*y)%p for x,y in zip(a[i],a[j])]
    return v

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return c

def norm(h,w,p):
    # determinant of multiplication by w modulo monic polynomial h
    d=len(h)-1
    def red(poly):
        u=poly[:]+[0]*d
        for i in range(len(u)-1,d-1,-1):
            for j,x in enumerate(h):
                u[i-d+j]=(u[i-d+j]-u[i]*x)%p
        return u[:d]
    return det([red([0]*j+w) for j in range(d)],p)

def contact_unit(p,z,m):
    # Direct evaluation of all denominators surviving at precision p^4.
    Q=p**4
    w=pow(z,p**3,Q)
    assert pow(w,p,Q)==w and w%p==z
    c=0
    for j in range(4):
        B=p**(4-j)
        l=(m//p**(3-j))%(B*(p-1))
        # blocks of period B(p-1) sum to zero by the root's geometric sum
        a=1
        for i in range(1,l+1):
            a=a*w%B
            if i%p: c=(c+p**j*a*pow(i,-1,B))%Q
    v=0
    assert c
    while c%p==0: c//=p;v+=1
    return v,c%p

def depth_one(p,z,m):
    b,j=divmod(m,p)
    zz=pow(z,p,p**2)
    assert pow(zz,p,p**2)==zz
    top=sum(pow(zz,i,p**2)*pow(i,-1,p**2) for i in range(1,b+1))%(p**2)
    assert top%p==0
    # The jth prefix of nonzero residue classes, repeated with ratio z.
    a=v=0
    x=1
    for i in range(1,p):
        x=(x*z)%p
        a=(a+x*pow(i,-1,p))%p
        if i==j:v=a
    tail=((pow(z,b,p)-1)*pow(z-1,-1,p)*a+pow(z,b,p)*v)%p
    unit=(top//p+tail)%p
    assert unit
    return 1,unit

import subprocess
from flint import arb,ctx,nmod_poly as Poly
from math import isqrt
Q=257
def gen(pmax):
    sieve=bytearray([1])*(pmax+1)
    for i in range(2,isqrt(pmax)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((pmax-i*i)//i+1)
    for p in range(7,pmax+1,6):
        if sieve[p] and chi(p,Q)==-1:
            yield p

ctx.prec=190
L=arb(9).log()+2*E*arb(Q).log()
def leading(p):
    k=(L/arb(p).log()).floor().unique_fmpz()
    assert k is not None and k>0
    b=(L-k*arb(p).log()).exp().floor().unique_fmpz()
    assert b is not None and 1<=b<p
    return int(b)
def scan(pmax,exe):
    panel=[(p,leading(p)) for p in gen(pmax)]
    print('count, terms',len(panel),sum(b for p,b in panel),flush=True)
    inp=''.join(f'{p} {b}\n' for p,b in panel)
    out=subprocess.run([exe],input=inp,capture_output=True,check=True,text=True,timeout=120)
    lines=out.stdout.splitlines()
    assert len(lines)==len(panel)
    hits=[]
    for (p,b),line in zip(panel,lines):
        r,*v=map(int,line.split())
        assert p==r and len(v)==9 and all(0<=x<p for x in v)
        if p<=15000:
            ref=[0]*9
            for i in range(1,b+1):
                ref[i%9]=(ref[i%9]+pow(i,-1,p))%p
            assert ref==v
        h=Poly(v,p)
        d=h.gcd(Poly([1,1,1],p)).degree()
        e=h.gcd(Poly([1,0,0,1,0,0,1],p)).degree()
        if d or e:
            hits.append((p,b,d,e))
    print('hits',hits)
    return hits

# Standalone proof of the three depth-one witnesses and p=19 cancellation.
def verify_small_contacts():
    for p,k,m,z,unit in [(103,11482574768783468,430,46,90),
                         (181,10237309326198902,27185,132,18),
                         (271,9499731055693321,19751,242,6)]:
        check_window(p,k,1,m,m+1)
        assert chi(p,257)==-1 and pow(p,128,257)==256
        b=m//p
        assert b<256
        H=Poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        assert H.gcd(Poly([1,1,1],p))==Poly([-z,1],p)
        assert H.gcd(Poly([1,0,0,1,0,0,1],p)).is_one()
        assert pow(z,3,p)==1 and z%p!=1 and nmod(3)==0
        assert depth_one(p,z,m)==(1,unit)
    check_window(19,18074282577070399,3,34745,34746)
    assert contact_unit(19,7,34745)==(3,17)
    assert contact_unit(19,17,34745)==(1,3)
    assert chi(19,257)==-1
    assert pow(7,3,19)==1 and pow(17,9,19)==1 and pow(17,3,19)!=1
    H=[0]+[2520//i for i in range(1,10)]
    assert sum(H)%257==190
    assert norm([1,1,1],H,257)==148
    assert norm([1,0,0,1,0,0,1],H,257)==45
    assert chi(148*45,257)==1
    assert chi(103*181*271,257)==-1
    print('three order-3 witnesses, the 19-pair, and the 257-character passed')

if __name__=='__main__':
    import sys
    assert len(sys.argv)==2,'pass the path to the compiled fold helper'
    verify_small_contacts()
    assert scan(1000000,sys.argv[1])==[(19,5,1,1),(103,4,1,0),(181,150,1,0),(271,72,1,0)]
