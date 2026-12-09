#!/usr/bin/env python3
"""Independent finite-field multiplication determinants for the 11-adic bands."""
from math import isqrt
P=11
sq={a*a%P for a in range(P)}

def geom(a,n,step):
    if n==0:return [1]+[0]*(len(a)-1),[0]*len(a)
    z,y=geom(a,n//2,step)
    z2=step(z,z)
    zy=step(z,y)
    y2=[(u+v)%P for u,v in zip(y,zy)]
    if n%2:return step(z2,a),[(u+v)%P for u,v in zip(y2,z2)]
    return z2,y2

def norm(f,v,step):
    d=len(v);a=[v]
    un=[0,1]+[0]*(d-2) if d>1 else [-f[0]%P]
    for i in range(1,d):a.append(step(a[-1],un))
    z=1
    for i in range(d):
        j=next((j for j in range(i,d) if a[j][i]),None)
        if j is None:return 0
        if j!=i:a[i],a[j]=a[j],a[i];z=-z
        ai=a[i][i]%P
        z=z*ai%P;inv=pow(ai,-1,P)
        for k in range(i+1,d):
            t=a[k][i]*inv%P
            if t:a[k]=[(u-t*v)%P for u,v in zip(a[k],a[i])]
    return z%P

def modf(m):
    f=[m*pow(i,-1,P)%P for i in range(1,m)];d=len(f)
    def step(a,b):
        r=[0]*(2*d-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):r[i+j]+=x*y
        for i in range(len(r)-1,d-1,-1):
            v=r[i]%P
            if v:
                for j,c in enumerate(f):r[i-d+j]-=v*c
        return [x%P for x in r[:d]]
    return f,step

def small_residue(n,m):
    f,step=modf(m)
    d=len(f)
    x=[0,1]+[0]*(d-2) if d>1 else [-f[0]%P]
    return norm(f,geom(x,n,step)[1],step)


def sign_test(n,m):
    a=small_residue(n,m)*n%P
    return 0 if a==0 else 1 if a in sq else -1


if __name__=='__main__':
    for m,T in ((2,5),(3,55),(4,120),(5,165)):
        f,step=modf(m)
        d=len(f)
        x=[0,1]+[0]*(d-2) if d>1 else [-f[0]%P]
        assert geom(x,T,step)==([1]+[0]*(d-1),[0]*d)
    assert small_residue(9,4)==6
    for s in range(1320):
        n=s*s
        assert small_residue(n,5) in sq
        test = s%30 in (3,27) and s%11!=0
        if test:
            assert n%120==9 and all(sign_test(n,m)==-1 for m in (2,3,4))
        assert (small_residue(n,5)==0) == (s%3==0 or s%5==0)
    samples = 0
    for e in range(1,257):
        q=11**e
        m=1 << (q.bit_length()-1)
        base=2*m if 4*q<=6*m else 4*m
        assert 8*q<=6*base and 7*base<=20*q
        if e<8:
            continue
        L=3*base//2
        s=330*(isqrt(L)//330+1)+3
        last=isqrt(q)//200000
        for j in {0,last//2,last}:
            root=s+330*j
            n=root*root
            assert root%330==3 and 6*base<=4*n<7*base
            assert sign_test(n,n//q)==-1
            samples += 1
    assert 6*2**29<=4*29373**2<7*2**29 and 29373**2//11**8==4
    assert sign_test(29373**2,4)==-1
    print("4 quotient periods, 1320 residue controls, 256 full dyadic cuts,",samples,"progression samples, band-four example verified")
