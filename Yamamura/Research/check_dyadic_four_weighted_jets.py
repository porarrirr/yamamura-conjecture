#!/usr/bin/env python3
"""Sparse exact cyclic checks for the quartile-four-jet congruence."""
from math import isqrt

def mul(a,b,n,B):
    c={}
    for i,u in a.items():
        for j,v in b.items():
            k=(i+j)%n
            c[k]=(c.get(k,0)+u*v)%B
    return {k:v for k,v in c.items() if v}

def coeff(n,t):
    k=n.bit_length()-1
    assert k>=t
    M=1<<k;B=1<<t
    out={}
    for d in range(t):
        step=M>>d
        for i in range(1,n//step+1,2):
            out[i*step%n]=(pow(i,-1,B)<<d)%B
    return out

def check(n,t=8,independent=False):
    M=1<<(n.bit_length()-1); B=1<<t
    assert 6*M<4*n<7*M and n%8==1 and M>=1024
    a=coeff(n,t)
    if independent:
        direct={}
        for i in range(1,n+1):
            o=i&-i
            c=((M//o)*pow(i//o,-1,B))%B
            if c: direct[i%n]=c
        assert a==direct
    minus={(i-M)%n:(-c)%B for i,c in a.items() if i!=M}
    term={0:1};inv={}
    for _ in range(t):
        for i,c in term.items():inv[i]=(inv.get(i,0)+c)%B
        term=mul(term,minus,n,B)
    inv={(i-M)%n:c for i,c in inv.items() if c}
    assert mul(inv,a,n,B)=={0:1}
    target=(-pow(sum(a.values()),-1,B))%B
    expected=[(n*inv.get((-e)%n,0)-sum(inv.values()))%B for e in range(2,6)]
    shift=[0]*4
    if t==9:
        assert M>=2048
        if 2*n==3*M+2: shift[0]=256
        if 3*n+5 in (5*M,19*M//4): shift[3]=256
    assert expected==[(target+x)%B for x in shift]
    return target

if __name__=="__main__":
    widths=[1024,2048,4096,8192,16384,32768,65536,131072]
    count=0
    for M in widths:
        s=isqrt(3*M//2)+1
        if not s%2:s+=1
        for j in (s,s+2,isqrt((7*M-1)//4)|1):
            n=j*j
            if 6*M<4*n<7*M:
                check(n,independent=M<=32768);count+=1
    for k in [20,30,50,75,100,150,250]:
        M=1<<k
        lo=isqrt(3*M//2)+1;hi=isqrt((7*M-1)//4)
        s=(lo+hi)//2|1
        check(s*s);count+=1
    print(count,"actual strict Q3 dyadic inverse controls")
    for k in range(11,22):
        M=1<<k
        mid=(isqrt(3*M//2)+isqrt(7*M//4))//2|1
        check(mid*mid,9)
        check(3*M//2+1,9)
        check((5*M-5)//3 if k%2==0 else (19*M//4-5)//3,9)
    print("33 exact ninth-digit controls, including all three exceptional shifts")
