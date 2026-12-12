#!/usr/bin/env python3
"""Exact arithmetic replay for the rank-three n = 3^E anchor.

The dynamical existence proof does not rely on a floating-point search.
All band inequalities are verified here using rational log intervals.
"""
from fractions import Fraction
from math import gcd,isqrt,lcm

Q=3
BASE=8
E=29090978288
K=46108109695
STEP=663390
PROBES=(
    (2213,2212,78,4149477185,1),
    (2237,2236,42,4143674064,4),
    (2273,568,70,4135114817,7),
)
REMOVED=(
    (2,0,2,1459,1458),
    (2,0,4,2917,1458),
    (2,1,2,487,486),
)

def isprime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def prime_divisors(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:
                n//=d
        d+=1
    if n>1:
        out.append(n)
    return out

def check_order(a,m,r):
    assert pow(a,r,m)==1 and all(pow(a,r//l,m)!=1 for l in prime_divisors(r))

def cauchy_candidates(q,A,R):
    """All (J,i,t) surviving the exact degree and Cauchy budget."""
    for J in range(R):
        L=A*q**J
        Q0=1
        i=0
        while Q0+2<L:
            bmin=Q0+(Q0*Q0+1)//2
            for t in range(2,(L*Q0-1)//bmin+1,2):
                yield J,i,t
            Q0*=q
            i+=1

def log_near_one(x,N=112):
    """Enclose log(x) for 1<=x<=2 using the positive atanh series."""
    assert 1<=x<=2
    t=(x-1)/(x+1)
    s=Fraction(0)
    power=t
    for j in range(N):
        s+=2*power/(2*j+1)
        power*=t*t
    error=2*power/((2*N+1)*(1-t*t))
    return s,s+error

def log_int(n):
    j=n.bit_length()-1
    a,b=log_near_one(Fraction(2))
    c,d=log_near_one(Fraction(n,1<<j))
    return j*a+c,j*b+d

def rem_interval(E,q,k,p):
    q0,q1=log_int(q)
    p0,p1=log_int(p)
    return E*q0-k*p1,E*q1-k*p0

def char(a,p):
    v=pow(a%p,(p-1)//2,p)
    assert v in (1,p-1)
    return v==p-1

def signs(e,p,m):
    a=p-2
    v=[(pow(a,pow(Q,e-j,m),p)-1)%p for j in range(4)]
    row=sum((char(v[j],p)^char(v[j+1],p))<<j for j in range(3))
    return row, char(v[0],p)^char(a-1,p)

def main():
    candidates=list(cauchy_candidates(Q,1,3))
    assert candidates==[r[:3] for r in REMOVED]
    periods=[]
    assert E>BASE and E%2==0 and (E-BASE)%STEP==0
    for J,i,t,p,r in REMOVED:
        assert p==1+t*Q**(BASE-J-i) and isprime(p)
        check_order(Q,p,r)
        assert STEP%r==0
        assert (1+t*pow(Q,E-J-i,p))%p==0
        assert E-J-i>BASE-J-i
        periods.append(r)
    low,hi=rem_interval(E,Q,K,2)
    assert log_near_one(Fraction(3,2))[1]<low<=hi<log_near_one(Fraction(7,4))[0]
    print("verified strict Q3",Q,E,K,float(low),float(hi))
    rows=[]
    for p,m,r,k,word in PROBES:
        assert isprime(p) and gcd(Q,m)==1
        check_order(-2,p,m)
        check_order(Q,m,r)
        assert STEP%r==0
        assert 2*p<=Q**BASE<3*p
        lo,hi=rem_interval(E,Q,k,p)
        assert log_int(2)[1]<lo<=hi<log_int(3)[0]
        base=signs(BASE,p,m)
        v=signs(E,p,m)
        assert v==base and v[0]==word
        rows.append(word)
        print("verified Band 2",p,k,word,"full_negative",v[1],float(lo),float(hi))
        periods.append(r)
    assert lcm(2,*periods)==STEP
    assert {rows[0]*a^rows[1]*b^rows[2]*c for a in (0,1)
            for b in (0,1) for c in (0,1)}==set(range(8))
    print("all three actual upper columns independent above the degree; p=2213 detects the full nonsquare")

if __name__=="__main__":
    main()
