from math import gcd
from fractions import Fraction as F
import sys, time, resource

EXCLUDED = {2, 3, 11, 13, 61}

def mul(a,b,p=None):
    c=(a[0]*b[0]-3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]-F(3,2)*a[1]*b[1]) if p is None else (a[0]*b[0]-3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]-3*pow(2,-1,p)*a[1]*b[1])
    return c if p is None else tuple(x%p for x in c)

def power(a,e,p=None):
    r=(1,0)
    while e:
        if e&1:r=mul(r,a,p)
        a=mul(a,a,p);e//=2
    return r

def norm(a,p=None):
    v=a[0]**2-F(3,2)*a[0]*a[1]+3*a[1]**2 if p is None else a[0]**2-3*pow(2,-1,p)*a[0]*a[1]+3*a[1]**2
    return v if p is None else v%p

def primes(limit):
    flags=bytearray(b'\1')*(limit+1); flags[:2]=b'\0\0'
    for j in range(2,int(limit**0.5)+1):
        if flags[j]:flags[j*j::j]=b'\0'*((limit-j*j)//j+1)
    return [j for j in range(2,limit+1) if flags[j]]

def legendre(a,p):
    return {0:0,1:1,p-1:-1}[pow(a%p,(p-1)//2,p)]

def trim(a):
    while a and not a[-1]: a.pop()
    return a

def rem(a,b,p):
    a=a.copy();inv=pow(b[-1],-1,p);terms=[(j,v) for j,v in enumerate(b) if v]
    while len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]*inv%p
        for j,v in terms:a[k+j]=(a[k+j]-c*v)%p
        trim(a)
    return a

def resultant(a,b,p):
    a,b=trim(a.copy()),trim(b.copy());r=1
    while len(b)>1:
        m,n=len(a)-1,len(b)-1;c=rem(a,b,p)
        if not c:return 0
        r=r*pow(b[-1],m-(len(c)-1),p)%p
        if m*n%2:r=-r
        a,b=b,c
    return r*pow(b[0],len(a)-1,p)%p if b else 0

def direct(p,e=1):
    q=p**e;n=(2*q-1)**2; A=[0]*(n+1)
    # Full degree normalized polynomial p^(2e) F_n modulo p, no Frobenius compression.
    for k in range(1,n+1):
        j=k;v=0
        while j%p==0:j//=p;v+=1
        if v==2*e:A[k]=pow(j,-1,p)
    return resultant([1]*n,A,p)

def expected(p,e):
    c=61*pow(256,-1,p)%p if e%2 and legendre(-39,p)==-1 else 1
    return c*pow(pow(3,-1,p),(2*p**e-1)**2-1,p)%p

def check(limit=10000):
    r=power((0,1),9);r=((r[0]-81)/F(81),r[1]/F(81));assert r==(F(-23,128),F(-179,256));assert norm(r)/F(11,2)==F(61,256)
    total=witnesses=0;direct_count=0
    for p in primes(limit):
        if p in EXCLUDED:continue
        for e in (1,2,3):
            n=(2*p**e-1)**2
            u=power((0,1),n,p);u=((u[0]-1)%p,u[1]);actual=norm(u,p)*pow(norm((-1,1),p),-1,p)%p
            actual=actual*pow(pow(3,-1,p),n-1,p)%p
            assert actual==expected(p,e),(p,e,actual,expected(p,e))
            total+=1;witnesses+=legendre(actual,p)==-1
        if p<=31:
            assert direct(p)==expected(p,1),(p,direct(p),expected(p,1));direct_count+=1
    print('quadratic-algebra checks:',total,'nonsquare residues:',witnesses,'full-degree Euclidean resultants:',direct_count)
    print('Python',sys.version.split()[0],'peak RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

if __name__=='__main__':
    t=time.monotonic();check();print('elapsed seconds',round(time.monotonic()-t,3))
