"""Exact mod-8 Gram checks for the conductor-resolved Q3 Hasse table."""
from functools import cache
from math import gcd
from sympy import divisors, factorint, mobius, totient

@cache
def ram(d,k):
    return sum(e*int(mobius(d//e)) for e in divisors(gcd(d,k)))

def gram(n,d,w):
    M=1<<(n.bit_length()-1)
    t=n//(M//4)
    assert t==6 and 6*M<4*n<7*M
    coeff={}
    for j in range(1,t+1):
        s=j;c=4
        while s%2==0:s//=2;c//=2
        k=((j-4)*(M//4))%d
        coeff[k]=(coeff.get(k,0)+c*pow(s,-1,8))%8
        if w:
            coeff[(k+1)%d]=(coeff.get((k+1)%d,0)-c*pow(s,-1,8))%8
    m=int(totient(d))
    diag=[sum(c*ram(d,(i+k)%d) for k,c in coeff.items())%8
          for i in range(2*m-1)]
    return [[diag[i+j] for j in range(m)] for i in range(m)]

def charnorm(A):
    n=len(A)
    v=[sum((x%2)<<j for j,x in enumerate(row))+(row[i]%2<<n)
       for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if (v[j]>>i)&1)
        v[i],v[j]=v[j],v[i]
        for j in range(n):
            if j!=i and (v[j]>>i)&1:v[j]^=v[i]
    w=[row>>n for row in v]
    return sum(w[i]*A[i][j]*w[j] for i in range(n) for j in range(n))%8

def determinant(A):
    A=[row[:] for row in A]
    n=len(A);d=1
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i]%2)
        if i!=j:A[i],A[j]=A[j],A[i];d=-d
        a=A[i][i]
        d=d*a%8
        r=A[i]
        inv=pow(a,-1,8)
        for j in range(i+1,n):
            t=A[j];c=t[i]*inv%8
            if c:
                t[i]=0
                for k in range(i+1,n):t[k]=(t[k]-c*r[k])%8
    return d%8

def table(d):
    r=int(totient(d))
    eta=int(d%3==0 and int(mobius(d//3))!=0)
    u=int(mobius(d)!=0)
    c=(r+4*(u+eta))%8
    D=5**eta %8
    qs=factorint(d)
    if len(qs)==1:
        q=int(next(iter(qs)))
        D=D*((-1)**((q-1)//2))*q%8
        DV=D*q%8
        extra=int(q%8 in (3,5))
    else:
        DV=D
        extra=0
    v=r//2
    return (c,D,(-1)**(u+extra)),(4*eta,DV,(-1)**(v*(v-1)//2))

def controls():
    tests=0
    for n in [25,49,441,1681,3249,3481,6561,1305**2]:
        M=1<<(n.bit_length()-1)
        if n%2==0 or not 6*M<4*n<7*M:continue
        for d in divisors(n):
            if d==1 or totient(d)>165:continue
            for w,exp in enumerate(table(d)):
                A=gram(n,int(d),w)
                D=determinant(A)
                C=charnorm(A)
                F=int(D in (3,5))
                E=((len(A)+4*F-C)%8)//2
                assert E%2==int(D in (3,7))
                sign=(-1)**(E*(E-1)//2)
                assert (C,D,sign)==exp,(n,d,w,C,D,sign,exp)
                tests+=1
    print('actual Q3 conductor Gram checks',tests,flush=True)
    for q in [3,5,7,11,13,17,23,29,31,41,59,79,83,113,233]:
        r,s=table(q*q)
        sign=(-1)**((q*(q-1)//2)*((q*(q-1)//2)-1)//2)
        assert r[2]==s[2]==sign
    print('prime-square top packet normalized total odd Hasse products both +1',flush=True)

if __name__=='__main__':controls()
