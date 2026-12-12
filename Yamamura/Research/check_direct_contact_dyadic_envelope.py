#!/usr/bin/env python3
"""Exact modulo-512 sparse inverse and modulo-256 direct contact word."""
from collections import defaultdict
from functools import lru_cache
from flint import nmod_poly

MOD=512
PREC=256

def q3(n):
    M=1<<(n.bit_length()-1)
    return 6*M<4*n<7*M

def mul(a,b):
    c=defaultdict(int)
    for i,u in a.items():
        for j,v in b.items():
            c[i+j]+=u*v
    return {i:v%MOD for i,v in c.items() if v%MOD}

@lru_cache(None)
def inverse_shape(L,band,c):
    u={-L:c%MOD}
    for j in range(1,band+1):
        if j==L: continue
        odd=j; e=0
        while odd%2==0:
            odd//=2; e+=1
        u[j-L]=((L>>e)*pow(odd,-1,MOD))%MOD
    u={i:a for i,a in u.items() if a}
    P={0:1}; inv={0:1}
    for j in range(1,9):
        P=mul(P,u)
        for i,a in P.items():
            inv[i]=(inv.get(i,0)+(-1)**j*a)%MOD
    A={i-L:a for i,a in inv.items() if a}
    return A,mul(A,A)

def inverse_traces(n):
    M=1<<(n.bit_length()-1)
    a=max(1,M//PREC)
    I,B=inverse_shape(M//a,n//a,M%MOD)
    def tr(P,j):
        return (n*sum(v for k,v in P.items() if (k*a+j)%n==0)-sum(P.values()))%MOD
    return [tr(I,j) for j in (0,1)]+[tr(B,j) for j in (0,1,2)]

def words(values):
    j,h,u,v,w=values
    N1=j*j-u; NX=h*h-w; NK=(j-h)**2-u+2*v-w
    assert not (N1%2 or NX%2 or NK%2)
    r,x,k=[(z//2)%PREC for z in (N1,NX,NK)]
    s=(r+x-k)%PREC
    D=(s*s-4*r*x)%PREC
    N=(r*h*h-s*h*j+x*j*j)%PREC
    # This is the word normalized by W in each jet direction.
    return j%PREC,h%PREC,r,x,k,s,D,N

def dense(n):
    M=1<<(n.bit_length()-1)
    x=nmod_poly([0,1],MOD)
    G=x**n-1
    a=[M%MOD]
    for j in range(1,n+1):
        o=j;e=0
        while o%2==0:o//=2;e+=1
        a.append(((M>>e)*pow(o,-1,MOD))%MOD)
    U=(nmod_poly(a,MOD)*x**(n-M))%G-1
    inv=nmod_poly([1],MOD); u=inv
    for j in range(1,9):
        u=(u*U)%G
        inv+=(-1)**j*u
    inv=(inv*x**(n-M))%G
    inv2=(inv*inv)%G
    def tr(P,j):
        Q=(P*x**j)%G
        return (n*int(Q[0])-int(Q(1)))%MOD
    return words([tr(inv,j) for j in (0,1)]+[tr(inv2,j) for j in (0,1,2)])

def finite_shape_certificate():
    variants=set()
    for b in range(384,448):
        inv,I2=inverse_shape(256,b,0)
        assert all(-1536<=i<=768 for i in inv|I2)
        c=inv.get(0,0)
        d=I2.get(0,0)
        v=sum(inv.values())%8
        variants.add((c,d,v))
        assert c%128==68 and d==208 and v%4==1
    print('64 Laurent bands; finite coefficient variants:',sorted(variants))

def finite_wrap_certificate():
    cases=0
    for s in range(5,1793,2):
        n=s*s
        if not q3(n):continue
        j,h,r,x,k,f,D,N=words(inverse_traces(n))
        assert (j-h)%8==4
        assert r%8==5 and x%8==1
        if n>=441: assert x%PREC==h*h%PREC
        if n==25:
            assert (D,k%64,N%64)==(112,40,40)
        elif n==49:
            assert (D,k%128,N%128)==(208,80,80)
        elif n==441:
            assert (D,k,N)==(16,224,224)
        else:
            assert D==16 and k==N==32*((n-13)//4%8)
        if n>=441:
            assert (N-x*k)%PREC==0 and (D-x*((j-h)**2-4*k))%PREC==0
        cases+=1
    for n in (25,49,441,841):
        assert dense(n)==words(inverse_traces(n))
    print('actual wrapped small-root cases:',cases,'four independent dense cyclic controls PASS')

if __name__=='__main__':
    finite_shape_certificate()
    finite_wrap_certificate()
