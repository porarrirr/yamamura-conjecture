#!/usr/bin/env python3
"""Exact Jacobi recursion and prime-power second-band witness checks."""
from math import gcd
from sympy import divisors, factorint, jacobi_symbol, legendre_symbol, mobius, n_order, isprime

def C(n):
    return (2**n+1)//3

def J(n,r):
    assert n>0 and r>0 and n%2 and r%2
    if gcd(n,r)>1:return 0
    sign=1
    while n>1 and r>1:
        n%=2*r
        if n>r:n=2*r-n;sign=-sign
        if n==1:break
        assert n<r
        if r<2*n:
            d=r-n;k=(n-1)//d
            n,r=n-k*d,r-k*d
        else:
            n,r=r,n;sign=-sign
    return sign

def B(r):
    num=den=1
    for d in divisors(r):
        mu=int(mobius(r//d))
        if mu==1:num*=C(d)
        elif mu==-1:den*=C(d)
    assert num%den==0
    return num//den

def correction(r):
    f=factorint(r);P=max(f);m=r//P**f[P]
    return int(P) if pow(-2,m,P)==1 and all(pow(-2,m//q,P)!=1 for q in factorint(m)) else 1

def primitive_sign(n,r):
    assert r>1 and gcd(n,r)==1
    s=1
    for d in divisors(r):
        if mobius(r//d):s*=J(n,d)
    P=correction(r)
    if P>1:
        z=(pow(2,n,3*P)+1)//3
        s*=int(legendre_symbol(z,P))
    return s

def direct_res(n,p,e):
    # Independent Euclidean resultant of G_n and coefficient-reduced p^e F_n.
    P=p**e; a=[1]*n;b=[0]*(n+1)
    for k in range(P,n+1,P):b[k]=pow(k//P,-1,p)
    def trim(a):
        while a and not a[-1]:a.pop()
        return a
    b=trim(b);z=1
    while len(b)>1:
        c=a[:]; da,db=len(a)-1,len(b)-1;iv=pow(b[-1],-1,p)
        while len(c)>=len(b):
            k=len(c)-len(b);v=c[-1]*iv%p
            for j,t in enumerate(b):c[k+j]=(c[k+j]-v*t)%p
            trim(c)
        if not c:return 0
        z=z*pow(b[-1],da-(len(c)-1),p)*(-1 if da*db%2 else 1)%p
        a,b=b,c
    return z*pow(b[0],len(a)-1,p)%p

def main():
    count=prim=pp=0
    for r in range(1,152,2):
        for n in range(1,302,2):
            assert J(n,r)==jacobi_symbol(C(n),C(r)),(n,r)
            count+=1
        if r==1:continue
        E=correction(r);v=B(r);assert v%E==0
        if E>1:assert v%E**2!=0
        for n in range(1,302,2):
            if gcd(n,r)>1:continue
            assert primitive_sign(n,r)==jacobi_symbol(C(n),v//E),(n,r)
            prim+=1
    for q in (3,7,11,19,23,31,43):
        for a in range(2,5):
            r=q**a
            # Exact residue of B modulo 20 without evaluating huge powers.
            # C_r/C_{r/q} computed instead as (2^r+1)/(2^(r/q)+1).
            v=(pow(2,r,20)+1)*pow(pow(2,r//q,20)+1,-1,20)%20
            assert v%4==1 and v%5 in (2,3)
            assert primitive_sign(r+4,r)==-1
            pp+=1
    r=10**100+1
    assert J(r-2,r)==1 and J(r+2,r)==-1
    examples=[(49,19,9,1),(841,19,9,2),(212521,87211,27,1),(27600838225,117371,121,2),(51549432025,135433,81,2),(6469789225,1459,243,3)]
    from math import isqrt
    for n,p,r,e in examples:
        assert isqrt(n)**2==n and n%8==1 and isprime(p)
        assert n_order(-2,p)==r and n%r==4 and primitive_sign(n,r)==-1
        assert 2*p**e<=n<3*p**e
        Q=1<<(n.bit_length()-1);assert 3*Q<=2*n and 4*n<7*Q
        v=(pow(2,n,p)+1)*pow(3,-1,p)%p
        assert v==(-5)%p and legendre_symbol(v,p)==-1
        if n<=1000:
            assert direct_res(n,p,e)==v*pow(2,-(n-1),p)%p
    print(f'PASS {count} direct Jacobi comparisons; {prim} primitive comparisons; {pp} prime-power checks; 2 huge near-diagonal checks; {len(examples)} hard-quarter witnesses (2 direct resultants)')
if __name__=='__main__':main()
