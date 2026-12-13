#!/usr/bin/env python3
"""Exact rotation words for the 953² upper split-companion corollary."""
from math import gcd, isqrt
from time import monotonic

from flint import nmod_poly


def poly(bits):
    return nmod_poly(bits,2)


def phi_stride(q,r):
    return poly([int(i%r==0) for i in range((q-1)*r+1)])


def root_word(q,p,g,z0,a,method):
    n=q*q
    m=q*(q-1)//2
    assert pow(z0,n,p)==1 and pow(z0,q,p)!=1
    assert (a-1)%q==0 and gcd(a,n)==1
    if method=="sieve":
        S=bytearray(p)
        for i in range(1,p//2+1):
            S[i*i%p]=1
        bit=lambda c: S[c]
    else:
        bit=lambda c: int(pow(c,(p-1)//2,p)==1)
    z,za=z0,pow(z0,a,p)
    out=[]
    at=[]
    for j in range(m):
        if z in (6048412,pow(6048412,-1,p)):
            at.append(j)
        assert z!=1 and za!=1
        out.append(bit((1-z)%p)^bit((1-za)%p))
        z,za=pow(z,g,p),pow(za,g,p)
    assert z in (z0,pow(z0,-1,p))
    return out,at


def agg(m,word,D):
    return [sum(D[(i+j)%m] for i in word)%2 for j in range(m)]


def small_control():
    q,p,g,z0,a=5,251,2,64,21
    D,_=root_word(q,p,g,z0,a,"sieve")
    assert D==list(map(int,"1001010010"))
    r,m=2,10
    assert all(poly(D[j::r]).gcd(phi_stride(q,1))==1 for j in range(r))
    assert poly(D).gcd(phi_stride(q,r))==phi_stride(q,1)
    A,B={4},{0,1,2,3}
    assert agg(m,A,D)==agg(m,B,D)
    assert len(A)%2!=len(B)%2
    assert all(2*sum(j%r==i for j in W)<q for W in (A,B) for i in range(r))
    print("q=5 aggregate countercontrol: fibre ranks full, global rank deficient")


def main():
    t=monotonic()
    q,p,g,z0=953,9082091,3,1024
    n=q*q
    m=q*(q-1)//2
    r=(q-1)//2
    M=113407
    assert m==4*M and M==119*q and p==10*n+1
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert pow(g,2*m,n)==1 and all(pow(g,2*m//d,n)!=1 for d in (2,7,17,q))
    assert all(M%f==0 and (m//f)%M for f in (7,17,119))
    assert gcd(M,r)==119
    assert n*2500+1==2270522501
    D,at=root_word(q,p,g,z0,429804,"sieve")
    assert at==[403665] and sum(D)==227140
    E=poly(D)
    assert E % poly([1]+[0]*(r-1)+[1])==0
    assert E.gcd(phi_stride(q,r))==1
    U,at2=root_word(q,p,g,z0,954,"euler")
    assert at2==at and sum(U)==227296
    V=[U[i]^U[i+M]^U[i+2*M]^U[i+3*M] for i in range(M)]
    assert sum(V)==56864 and poly(V).gcd(phi_stride(q,119))==1
    print("seed index",at[0],"full cyclic rank",m-r,
          "full word",sum(D),"independent unfolded/folded",sum(U),sum(V))
    small_control()
    print("exact FLINT replay seconds",round(monotonic()-t,2))


if __name__=="__main__":
    main()
