#!/usr/bin/env python3
"""Exact controls for the shared invertible harmonic block."""
from fractions import Fraction
from math import comb, gcd, isqrt, lcm
from itertools import combinations
from flint import fmpq, fmpq_mat, fmpz, fmpz_poly

def sub(A,rows,cols):
    return fmpq_mat([[A[i,j] for j in cols] for i in rows])

def split(A,indices):
    rest=[i for i in range(A.nrows()) if i not in indices]
    E=sub(A,indices,indices); F=sub(A,indices,rest)
    EI=E.inv()
    return E,sub(A,rest,rest)-F.transpose()*EI*F

def integral_gram(n,k,L):
    X=fmpz_poly([0,1]);A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    T=(1-X)**k*A%(X**n-1)
    return fmpq_mat([[T[-(i+j)%n] for j in range(n-1)] for i in range(n-1)])

def square_rat(x):
    x=Fraction(str(x))
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def rank_mod(A,p):
    def r(t):
        return int(t.numer())*pow(int(t.denom()),-1,p)%p
    rows=[[r(A[i,j]) for j in range(A.ncols())] for i in range(A.nrows())]
    c=0
    for j in range(A.ncols()):
        k=next((k for k in range(c,len(rows)) if rows[k][j]),None)
        if k is None: continue
        rows[c],rows[k]=rows[k],rows[c]
        w=pow(rows[c][j],-1,p)
        for k in range(c+1,len(rows)):
            if rows[k][j]:
                scale=rows[k][j]*w%p
                rows[k][j:]=[(u-scale*v)%p for u,v in zip(rows[k][j:],rows[c][j:])]
        c+=1
    return c

def diagonal(A):
    a=[[A[i,j] for j in range(A.ncols())] for i in range(A.nrows())]
    n=len(a);d=[]
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][k]),None)
        if k is None:
            k,j=next((k,j) for k in range(i,n) for j in range(k+1,n) if a[k][j])
            for l in range(i,n):
                if l!=k:
                    a[k][l]+=a[j][l];a[l][k]=a[k][l]
            a[k][k]=2*a[j][k]
        if k!=i:
            a[k],a[i]=a[i],a[k]
            for row in a: row[k],row[i]=row[i],row[k]
        D=a[i][i]
        d.append(int(D.numer())*int(D.denom()))
        for j in range(i+1,n):
            c=a[j][i]/D
            for k in range(j,n):
                a[j][k]-=c*a[i][k];a[k][j]=a[j][k]
    return d

def parity_unit(z,p):
    # Square-scale a rational to an integral representative.
    if isinstance(z,fmpq):
        z=int(z.numer())*int(z.denom())
    v=0
    while not z%p:
        z//=p;v^=1
    return v,z%p

def symbol(left,right,p):
    a,u=left;b,v=right
    return 1 if pow((-1 if a and b else 1)*pow(u,b,p)*pow(v,a,p),(p-1)//2,p)==1 else -1

def hsign(diag,p):
    z=[parity_unit(a,p) for a in diag]
    e=1
    for x,y in combinations(z,2):e*=symbol(x,y,p)
    return e

def small_prime_supported(x,n):
    a=int(x)
    for j in range(2,n+1):
        while a%j==0:a//=j
    return a==1

def strip_small(x,n):
    for j in range(2,n+1):
        while x%j==0:x//=j
    return x

def test(n,primes,expected_support):
    h=(n-1)//2; s=isqrt(n);L=lcm(*range(1,n+1))
    assert s*s==n
    O=1
    for j in range(1,h+1):O*=2*j+1
    boundary={
        2:O*(1+(s*comb(2*h,h-1))**2),
        1:O*((h+1)-h*(s*comb(2*h,h))**2)
    }
    all_ranks={}
    for k in (2,1):
        B=integral_gram(n,k,L)
        E,T=split(B,range(1,h))
        dt=T.det();db=B.det()
        assert T.nrows()==h+1 and E.det()*dt==db
        t_inv=T.inv()
        content=0
        for j in range(h+1):
            z=dt*t_inv[j,h]
            assert small_prime_supported(z.denom(),n)
            content=gcd(content,int(z.numer()))
        assert strip_small(content,n)==expected_support
        assert all(small_prime_supported(T[i,j].denom(),n)
                   for i in range(h+1) for j in range(h+1))
        H=sub(B,range(h),range(h))
        assert square_rat(H.det()/boundary[k])
        # Gaussian elimination in reverse monomial order proves that
        # these small squareclass diagonals represent the peeled block.
        rev=list(reversed(range(h-1)))
        dE=diagonal(sub(E,rev,rev));dT=diagonal(T);dB=diagonal(B)
        expected=[L*(2*j+3)*(1 if k==2 else -(j+1)*(j+2)) for j in range(h-1)]
        assert all(square_rat(fmpq(a,b)) for a,b in zip(dE,expected))
        for p in primes:
            val,unit=parity_unit(db,p)
            e=hsign(dE,p); t=hsign(dT,p)
            cross=symbol(parity_unit(E.det(),p),parity_unit(dt,p),p)
            assert hsign(dB,p)==e*t*cross
            if not val and pow(unit,(p-1)//2,p)==1:
                assert cross==symbol(parity_unit(E.det(),p),(0,p-1),p)
            if p>n:
                assert rank_mod(E,p)==h-1 and e==1
                if not val:
                    assert cross==1 and hsign(dB,p)==t
                r=B.nrows()-rank_mod(B,p)
                assert r==T.nrows()-rank_mod(T,p)
                all_ranks[(p,k)]=r
                if k==2 and p%4==3:
                    assert H.det().numer()%p
                if k==1 and pow(n*n-1,(p-1)//2,p)==p-1:
                    assert H.det().numer()%p
    for p in primes:
        if p>n:
            assert all_ranks[(p,1)]==all_ranks[(p,2)]
    print("actual",n,"peeled size",h-1,"complement size",h+1,
          "above-degree adjugate content",expected_support,"coranks",all_ranks,flush=True)

if __name__=="__main__":
    test(9,[3,5,7,11,13,1129,35279],1)
    test(25,[3,5,7,31,41,47,691,811,4572551],31)
    test(49,[3,5,7,11,53,59,151,2309,49391],1)
    test(81,[3,5,7,11,83,89,97,163],1)
