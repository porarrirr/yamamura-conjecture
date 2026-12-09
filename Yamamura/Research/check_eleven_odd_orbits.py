#!/usr/bin/env python3
"""Independent lift and blocked checks for odd nonsplit Frobenius orbits."""
from math import isqrt, prod

P = 11
MOD = P*P
ROWS = (
    (6, [6,3,2,-4,-1], 80525, [(5,2),(3221,1)], 16105, [(11,40,1336715),(13,47,14542815)]),
    (8, [-3,4,-1,2,-5,5,-2], 9743585, [(5,1),(43,1),(45319,1)], 9743585,
     [(19,68,22127681535),(21,75,243326548205)]),
)


def add(a,b,M):
    return [(x+y)%M for x,y in zip(a,b)]


def scale(a,c,M):
    return [x*c%M for x in a]


def mul(a,b,f,M):
    d=len(f)
    r=[0]*(2*d-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    for j in range(len(r)-1,d-1,-1):
        c=r[j]%M
        for i,y in enumerate(f):
            r[j-d+i]-=c*y
    return [x%M for x in r[:d]]


def power(a,k,f,M):
    z=[1]+[0]*(len(f)-1)
    while k:
        if k&1:
            z=mul(z,a,f,M)
        a=mul(a,a,f,M)
        k//=2
    return z


def harmonic(a,k,f,M):
    z=[0]*len(f)
    v=[1]+[0]*(len(f)-1)
    for j in range(1,k+1):
        v=mul(v,a,f,M)
        z=add(z,scale(v,pow(j,-1,M),M),M)
    return z


def isprime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))


def lift_check(f,T,fs):
    d=len(f)
    X=[0,1]+[0]*(d-2)
    one=[1]+[0]*(d-1)
    assert all(isprime(q) for q,_ in fs) and prod(q**e for q,e in fs)==T
    assert power(X,P**d,f,P)==X
    assert all((a**d+sum(v*a**j for j,v in enumerate(f)))%P for a in range(P))
    assert power(X,T,f,P)==one
    assert all(power(X,T//q,f,P)!=one for q,_ in fs)
    # Solve t^T=1 by Newton correction in the unit group, independently
    # of raising X to p^d.
    err=[(v-w)%MOD for v,w in zip(power(X,T,f,MOD),one)]
    assert all(x%P==0 for x in err)
    corr=add(one,scale(err,-pow(T,-1,MOD),MOD),MOD)
    t=mul(X,corr,f,MOD)
    assert t==power(X,P**d,f,MOD) and power(t,T,f,MOD)==one
    return t


def digit_check(m,f,t):
    d=len(f)
    zero=[0]*d
    one=[1]+[0]*(d-1)
    a=power(t,P,f,MOD)
    H=harmonic(a,m,f,MOD)
    assert all(x%P==0 for x in H)
    inv=[x//P for x in H]
    S=zero
    for j in range(m):
        S=add(S,power(a,j,f,P),P)
    main=mul(S,harmonic(t,P-1,f,P),f,P)
    for first in (0,1):
        direct=scale(one,P*first,MOD)
        for b in range(11):
            # Each direct computation includes all active indices.
            direct=scale(one,P*first,MOD)
            for j in range(1,m*P+b+1):
                scale_mode,i=(1,j//P) if j%P==0 else (P,j)
                direct=add(direct,scale(power(t,j,f,MOD),
                                        scale_mode*pow(i,-1,MOD),MOD),MOD)
            assert all(x%P==0 for x in direct)
            tail=mul(power(a,m,f,P),harmonic(t,b,f,P),f,P)
            block=add(add(inv,main,P),add(tail,scale(one,first,P),P),P)
            assert [x//P for x in direct]==block and block!=zero


def sign(x):
    e=pow(x%P,5,P)
    return -1 if e==P-1 else e


def times_x(a,f):
    return [(a[i-1]-(a[-1]*f[i]))%P if i else (-a[-1]*f[0])%P
            for i in range(len(f))]


def norm(x,f):
    M=[list(x)]
    for _ in range(1,len(f)):
        M.append(times_x(M[-1],f))
    z=1
    for i in range(len(f)):
        j=next((j for j in range(i,len(f)) if M[j][i]),None)
        if j is None:return 0
        if j!=i:
            M[i],M[j]=M[j],M[i]
            z=-z
        a=M[i][i]
        z=z*a%P
        ai=pow(a,-1,P)
        for j in range(i+1,len(f)):
            c=M[j][i]*ai
            M[j]=[(x-c*y)%P for x,y in zip(M[j],M[i])]
    return z


def signs6():
    f=ROWS[0][1]; T=ROWS[0][2]; g=38418
    assert g*g%T==T-1
    one=[1,0,0,0,0]; X=times_x(one,f)
    denom=sign(norm(add(X,scale(one,-1,P),P),f))
    rr={s*s%T for s in range(T)}
    a=one
    signs={}
    for j in range(T):
        if j in rr:
            signs[j]=denom*sign(norm(add(a,scale(one,-1,P),P),f))
        a=times_x(a,f)
    assert a==one
    histogram={u:sum(signs[s*s%T]==u for s in range(T)) for u in (-1,0,1)}
    assert histogram=={-1:40260,0:5,1:40260}
    assert all(signs[(g*s)**2%T]==-signs[s*s%T] for s in range(T))
    assert signs[g*g%T]==-1
    print("sixth band full odd-root classes modulo 80525",histogram)


def signs8():
    f=ROWS[1][1];T=ROWS[1][2];U=T//5;g=5846152
    assert g%5==2 and g%U==1
    one=[1]+[0]*6;X=times_x(one,f)
    denom=sign(norm(add(X,scale(one,-1,P),P),f))
    vals=[]
    for r in range(5):
        s=U*r
        a=power(X,s*s%T,f,P)
        vals.append(denom*sign(norm(add(a,scale(one,-1,P),P),f)))
    assert sorted(vals)==[-1,-1,0,1,1]
    print("eighth band restricted root class signs", vals)


if __name__=='__main__':
    cells=0
    for m,f,T,fs,D,examples in ROWS:
        assert f==[(m*pow(j,-1,P))%P if c>=0 else (m*pow(j,-1,P))%P-P
                   for j,c in enumerate(f,1)]
        assert D==prod(q**((e+1)//2) for q,e in fs)
        t=lift_check(f,T,fs)
        digit_check(m,f,t)
        cells+=22
        for e,k,s in examples:
            n=s*s
            assert s%2==1 and s%11!=0 and s%D==0 and n%T==0
            assert m*P**e<=n<(m+1)*P**e and 6*2**k<=4*n<7*2**k
            print('band',m,'s',s,'n',n,'e',e,'k',k,'valuation',len(f)-e*(n-1))
    print('two exact order/lift certificates and',cells,'independent derivative-free first-order blocks')
    signs6()
    signs8()
