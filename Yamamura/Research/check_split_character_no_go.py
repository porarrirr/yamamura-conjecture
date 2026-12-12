"""Exact small packet congruences and nonneutral auxiliary controls at 953²."""
from math import isqrt,lcm

from flint import fmpz,fmpz_poly


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def actual(q,a):
    n=q**(2*a)
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    out=[]
    for j in range(1,2*a+1):
        d=q**(j-1)
        C=fmpz_poly([int(i%d==0) for i in range((q-1)*d+1)])
        w=C.resultant(A)
        assert w>0 and w%(d*q)==1
        assert w.jacobi(fmpz(q))==1
        out.append(w.bit_length())
    print(q,a,"packet bit lengths",out,"all residues 1 at own conductor",flush=True)


def aux953():
    q=953;n=q*q
    x,y=2,1
    for _ in range(q):
        x,y=y,x+y
    for N in (x,2**q-1):
        p=next(p for j in range(2,1000,2)
               if (p:=j*n+1)>n and prime(p) and fmpz(p).jacobi(fmpz(N))==-1)
        assert p%n==1 and pow(q,(p-1)//2,p)==1
        print("fully split but negative probe prime",p,"modulus bits",N.bit_length(),flush=True)


if __name__=="__main__":
    for q,a in ((3,1),(5,1),(7,1),(11,1),(19,1),(3,2),(5,2)):
        actual(q,a)
    aux953()
