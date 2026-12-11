"""Exact square-root-period pair construction and Band-2 controls."""
from collections import Counter
from math import gcd, isqrt
from flint import nmod_poly
from sympy import factorint, n_order, primerange, sqrt_mod


def zero_period(d):
    z=1
    for ell,k in factorint(d).items():
        z*=int(ell)**((int(k)+1)//2)
    return z


def square_basis(d,i):
    for a in range(1,isqrt(d)+1):
        b=isqrt(d-a*a)
        if b*b==d-a*a:
            for B in (b,-b):
                if (B-i*a)%d==0:
                    assert B and gcd(a,B)==1
                    return a,B
    raise AssertionError("missing Gaussian basis")


def round_nearest(n,d):
    return (2*n+d)//(2*d)


def four_pairs(T,M,r,d,i,basis):
    assert gcd(M,d)==1
    a,b=basis
    assert a*a+b*b==d and (b-i*a)%d==0 and (i*i+1)%d==0
    z=zero_period(d)
    w=(M*a,M*b) if (M*a)%z else (-M*b,M*a)
    assert w[0]%z
    W=5*M*(isqrt(d-1)+1)
    s0=r
    t0=r+M*((i-1)*r*pow(M,-1,d)%d)
    X,Y=2*T+W-w[0]-2*s0,2*T+W-w[1]-2*t0
    l=round_nearest(a*X+b*Y,2*M*d)
    j=round_nearest(-b*X+a*Y,2*M*d)
    B=(s0+M*(l*a-j*b),t0+M*(l*b+j*a))
    pairs=[tuple(B[k]+t*w[k] for k in (0,1)) for t in (-1,0,1,2)]
    assert all(T<=s<=T+W and T<=t<=T+W and s%M==t%M==r%M
               and (t-i*s)%d==0 for s,t in pairs)
    return W,pairs


def direct_sign(s,p):
    v=(1-pow(-2,s*s,p))*pow(3,-1,p)%p
    if v==0:
        return 0
    return 1 if pow(v,(p-1)//2,p)==1 else -1


def q3(n):
    a=1<<(n.bit_length()-1)
    return 3*a<=2*n and 4*n<7*a


def certify_pair(T,M,r,p,d,i,basis,counts):
    W,rows=four_pairs(T,M,r,d,i,basis)
    exclusions=[[j for j,(s,t) in enumerate(rows) if s%zero_period(d)==0],
                [j for j,(s,t) in enumerate(rows) if s%p==0],
                [j for j,(s,t) in enumerate(rows) if t%p==0]]
    assert all(len(q)<=1 for q in exclusions)
    counts.update(tuple(k for k,q in enumerate(exclusions) if q))
    good=[]
    for s,t in rows:
        if not s%p or not t%p or s%zero_period(d)==0:
            continue
        c,d1=direct_sign(s,p),direct_sign(t,p)
        assert c in (-1,1) and c==-d1
        good.append(s if c==-1 else t)
    assert good
    return W,min(good)


def exact_full_resultant(s,p,e):
    n=s*s
    x=nmod_poly([0,1],p)
    coeff=[0]*(n+1)
    u=p**e
    for j in range(1,n+1):
        a,k=0,j
        while k%p==0:
            a,k=a+1,k//p
        coeff[j]=pow(p,e-a,p)*pow(k,-1,p)%p
    assert n//u==2
    N=nmod_poly([1]*n,p).resultant(nmod_poly(coeff,p))
    v=(1-pow(-2,n,p))*pow(3,-1,p)%p
    assert int(N)==pow(2,1-n,p)*v%p and direct_sign(s,p)==-1


def main():
    counts=Counter()
    tested=0
    actual=[]
    reps=[]
    for p0 in primerange(11,20000):
        p=int(p0)
        if p%8!=3 or any(ell%4!=1 for ell in factorint((p-1)//2)):
            continue
        d=int(n_order(-2,p))
        i=int(sqrt_mod(-1,d))
        basis=square_basis(d,i)
        reps.append((p,d))
        for M in (2,6,10,14,22,30,42):
            if gcd(M,d*p)>1:
                continue
            for h in (0,1,9,38,101,4701,10**40+19):
                certify_pair(500+h,M,1+2*(h%11),p,d,i,basis,counts)
                tested+=1
        for e in (2,3,4,6):
            M=6
            if gcd(M,d*p)>1:
                continue
            L=isqrt(2*p**e-1)+1
            U=isqrt(3*p**e-1)
            for T in (L,(L+U)//2):
                W,s=certify_pair(T,M,3,p,d,i,basis,counts)
                if T+W>U or not q3(T*T) or not q3((T+W)**2):
                    continue
                assert s%6==3 and s>3 and s*s//p**e==2 and q3(s*s)
                actual.append((p,e,d,T,W,s))
    print("prime detectors:",len(reps),"progression windows:",tested,
          "discard checks:",sorted(counts.items(),key=str))
    print("actual strict-Q3 composite witnesses:",len(actual),actual[:5])
    print("first actual interval shorter than period:",
          next(row for row in actual if row[4]<row[2]))
    for s,p in ((57,1091),(81,2411),(111,4139),(117,5051),(159,8747),(165,9371)):
        assert q3(s*s) and s%6==3
        exact_full_resultant(s,p,1)
    # The inverse-pair method cannot guarantee intervals much smaller than sqrt(d).
    d,i,L=953,442,20
    blocked=[T for T in range(d) if not any((t-i*s)%d==0
                    for s in range(T,T+L+1) for t in range(T,T+L+1))]
    assert blocked and len(blocked)>=d-(2*L+1)*(L+1)
    print('exact inverse-pair-free starts, length 20 and period 953:',len(blocked))
    assert all(counts[t]>0 for t in (0,1,2))
    assert any(d%25==0 for p,d in reps) and any(d<(p-1)//2 for p,d in reps)


if __name__=="__main__":
    main()
