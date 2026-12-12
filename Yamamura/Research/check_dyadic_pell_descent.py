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

def pele(x,y):
    assert x*x-114*y*y==-15 and x>=0 and y>0
    steps=0
    while y>=9:
        u=abs(1025*x-10944*y);v=1025*y-96*x
        assert u*u-114*v*v==-15 and 0<v<y and (y-v)%4==0
        x,y=u,v;steps+=1
    assert (x,y)==(21,2)
    return steps

def inverse(n,t):
    a=coeff(n,t);M=1<<(n.bit_length()-1); B=1<<t
    diff={(i-M)%n:(-c)%B for i,c in a.items() if i!=M}
    term={0:1}; inv={}
    for _ in range(t):
        for i,c in term.items():inv[i]=(inv.get(i,0)+c)%B
        term=mul(term,diff,n,B)
    inv={(i-M)%n:c for i,c in inv.items() if c}
    assert mul(inv,a,n,B)=={0:1}
    return a,inv

def unit_scale(n,B):
    # L_n/M modulo B, never form the huge lcm.
    prime=[True]*(n+1);c=1
    for p in range(2,n+1):
        if prime[p]:
            if p!=2:
                q=p
                while q*p<=n:q*=p
                c=c*q%B
            for i in range(p*p,n+1,p):prime[i]=False
    return c

def norm_b(n,t):
    """Truncated determinant of (identity + 2D), by Newton traces."""
    P=t+sum((i&-i).bit_length()-1 for i in range(1,t)); B=1<<P
    M=1<<(n.bit_length()-1)
    a=coeff(n,t)
    d={(i-M)%n:c//2 for i,c in a.items() if i!=M}
    traces=[n-1];term={0:1}
    for _ in range(1,t):
        term=mul(term,d,n,B)
        traces.append((n*term.get(0,0)-sum(term.values()))%B)
    es=[1]
    for k in range(1,t):
        g=k&-k
        w=sum((-1)**(j-1)*es[k-j]*traces[j] for j in range(1,k+1))%B
        assert w%g==0
        B//=g
        es.append(w//g*pow(k//g,-1,B)%B)
    return sum((1<<i)*z for i,z in enumerate(es))%(1<<t)

def jets(n,t):
    B=1<<t
    a,inv=inverse(n,t)
    c=unit_scale(n,B)
    W=pow(c,n-1,B)*norm_b(n,t)%B
    ang=[(n*inv.get((-e)%n,0)-sum(inv.values()))%B for e in range(2,6)]
    a1=c*sum(a.values())%B
    j=[W*pow(c,-1,B)*v%B for v in ang]
    return W,a1,j

if __name__=="__main__":
    assert [(x,y) for y in range(1,9) for x in range(86) if x*x-114*y*y==-15]==[(21,2)]
    for ori in ((21,2),(-21,2)):
        x,y=ori
        for k in range(22):
            assert pele(abs(x),y)==k
            x,y=1025*x+10944*y,96*x+1025*y
    for n in (1681,2025,3249,3481,6241,6561,6889,7225):
        t=9; w,a,j=jets(n,t)
        z=[v*a*pow(w,-1,1<<t)%(1<<t) for v in j]
        print(n,"W",w,"A1",a,"jets",j,"normalized",z,flush=True)
        assert all(v%256==255 for v in z)
        assert z==([511,255,511,511] if n in (1681,2025) else [511]*4)
    print("44 exact Pell descent controls; all actual upper-half jet profiles agree as predicted")
