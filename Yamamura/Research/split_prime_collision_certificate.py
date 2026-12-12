from math import gcd
from sympy import factorint, isprime
import sys

def horner(coeff, x, p):
    a = 0
    for c in reversed(coeff):
        a = (a*x+c)%p
    return a

def dft(a, w, p):
    n=len(a)
    if n==1:return a
    q=next(q for q in range(3,n+1,2) if n%q==0)
    m=n//q
    b=[dft(a[r::q],pow(w,q,p),p) for r in range(q)]
    W=[1]*n
    for j in range(1,n):W[j]=W[j-1]*w%p
    return [sum(b[r][k%m]*W[k*r%n] for r in range(q))%p for k in range(n)]

def check(n,p,w,expected,direct=False):
    assert isprime(p) and p>n and (p-1)%n==0
    assert pow(w,n,p)==1
    assert all(pow(w,n//q,p)!=1 for q in factorint(n))
    c=[1]+[pow(k,-1,p) for k in range(1,n+1)]
    c[0]=(c[0]+c.pop())%p
    vals=dft(c,w,p)
    indices=range(n) if direct else sorted(set([0,1,n-1]+[j for j,_ in expected]))
    for j in indices:assert vals[j]==horner(c,pow(w,j,p),p)
    hits=[j for j in range(1,n) if vals[j]==0]
    assert hits==[j for j,_ in expected]
    C=[1]+[pow(k,-1,p*p) for k in range(1,n+1)]
    unit=n%p
    for j in range(1,n):
        if vals[j]:unit=unit*vals[j]%p
    for j,u in expected:
        z=pow(w,j,p)
        assert 0<u<p and horner(C,z,p*p)==p*u
        assert horner(C,z+p,p*p)==p*u
        unit=unit*u%p
        print('n,p,j,order,z,F/p:',n,p,j,n//gcd(j,n),z,u)
    assert n%4==1
    char=pow(unit,(p-1)//2,p)
    print('normalized discriminant unit:',unit,'Legendre:',1 if char==1 else -1)
    return unit,char

assert check(1089,2179,25,[(677,1965),(858,1441)],True)==(972,2178)
print(check(42025,252151,64,[(5597,118597),(28000,182212)]))
print(check(47961,95923,9,[(9043,88685),(38748,87944)]))
print('Python',sys.version.split()[0])
