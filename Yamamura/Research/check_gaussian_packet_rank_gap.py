"""Exact rank-two lattice windows for two actual cyclotomic packets."""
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


def rounded_pairs(T,M,r,d,i,basis,half):
    assert gcd(M,d)==1
    a,b=basis
    assert a*a+b*b==d and (b-i*a)%d==0 and (i*i+1)%d==0
    z=zero_period(d)
    w=(M*a,M*b) if (M*a)%z else (-M*b,M*a)
    assert w[0]%z
    W=(2*half+2)*M*(isqrt(d-1)+1)
    s0=r
    t0=r+M*((i-1)*r*pow(M,-1,d)%d)
    X,Y=2*T+W-2*s0,2*T+W-2*t0
    l=round_nearest(a*X+b*Y,2*M*d)
    j=round_nearest(-b*X+a*Y,2*M*d)
    B=(s0+M*(l*a-j*b),t0+M*(l*b+j*a))
    pairs=[tuple(B[k]+t*w[k] for k in (0,1)) for t in range(-half,half+1)]
    assert all(T<=s<=T+W and T<=t<=T+W and s%M==t%M==r%M
               and (t-i*s)%d==0 for s,t in pairs)
    return W,pairs



def band(n,p):
    e=0
    while n>=p:
        n//=p
        e+=1
    return e,n


def q3(n):
    a=1<<(n.bit_length()-1)
    return 3*a<=2*n and 4*n<7*a


def row(s,p):
    out=[]
    for e in (s,s*s):
        a=(1-pow(-2,e,p))*pow(3,-1,p)%p
        assert a
        out.append(int(pow(a,(p-1)//2,p)==p-1))
    return tuple(out)


def cert(T,M,r,p1,d1,p2,d2,i,basis,fixed,counts):
    assert gcd(M,d1)==1
    r+=M*((-1-r)*pow(M,-1,d1)%d1)
    M*=d1
    if fixed:
        r+=M*((1-r)*pow(M,-1,p1)%p1)
        M*=p1
    assert gcd(M,d2*p2)==1
    W,ps=rounded_pairs(T,M,r,d2,i,basis,2 if fixed else 3)
    zz=zero_period(d2)
    bad=[[j for j,(s,t) in enumerate(ps) if s%zz==0]]
    for p in ([p2] if fixed else [p1,p2]):
        bad.extend([j for j,z in enumerate(ps) if z[k]%p==0] for k in (0,1))
    assert len(bad[0])<=(1 if fixed else 2)
    assert all(len(l)<=1 for l in bad[1:])
    counts.update(tuple(j for j,l in enumerate(bad) if l))
    gone=set().union(*map(set,bad))
    assert gone!=set(range(len(ps)))
    for j,(s,t) in enumerate(ps):
        if j not in gone:
            assert s%p1 and t%p1 and row(s,p1)==row(t,p1)==(1,0)
            assert row(s,p2)[1]+row(t,p2)[1]==1
            return W,s if row(s,p2)[1] else t
    raise AssertionError("no regular pair")


def dense_packet(s,p):
    n=s*s
    e,b=band(n,p)
    assert b==2 and s%p
    F=[pow(p,e,p)]
    for j in range(1,n+1):
        a,k=0,j
        while k%p==0:
            a,k=a+1,k//p
        F.append(pow(p,e-a,p)*pow(k,-1,p)%p)
    F=nmod_poly(F,p)
    A=nmod_poly([1]*s,p)
    S=nmod_poly([1]*n,p)
    J=(int(A.resultant(F)),int(S.resultant(F)))
    assert all(J)
    assert tuple(int(pow(v,(p-1)//2,p)==p-1) for v in J)==row(s,p)


def main():
    det=[]
    for p0 in primerange(11,14000):
        p=int(p0)
        if p%8==3 and all(l%4==1 for l in factorint((p-1)//2)):
            d=int(n_order(-2,p))
            i=int(sqrt_mod(-1,d))
            det.append((p,d,i,square_basis(d,i)))
    attempts=Counter()
    counts=Counter()
    actual=[]
    fixed_actual=[]
    for a,(p1,d1,_,_) in enumerate(det):
        nearby=[(False,item) for item in det[a+1:a+4] if item[0]<2*p1]
        if p1==11:
            nearby += [(True,item) for item in det[5:85]]
        for fixed,(p2,d2,i,basis) in nearby:
            step=6
            if gcd(d1*d2,step)>1 or gcd(d1,d2)>1 or gcd(p2,step*d1*p1)>1:
                continue
            if fixed and gcd(p1,step*d1*d2)>1:continue
            for j in (0,1,41,8001,10**90):
                cert(100+j,step,3,p1,d1,p2,d2,i,basis,fixed,counts)
                attempts[fixed]+=1
            for e2 in (4,5,6,7,8,9):
                L0,U0=2*p2**e2,3*p2**e2
                for e1 in {band(L0,p1)[0],band(U0-1,p1)[0]}:
                    L,U=max(L0,2*p1**e1),min(U0,3*p1**e1)
                    if L>=U:continue
                    for k in {(L.bit_length()-1),((U-1).bit_length()-1)}:
                        LL,UU=max(L,3*2**(k-1)),min(U,7*2**(k-2))
                        if LL>=UU:continue
                        T=isqrt(LL-1)+1
                        W,s=cert(T,step,3,p1,d1,p2,d2,i,basis,fixed,counts)
                        if (T+W)**2>=UU:continue
                        assert q3(s*s) and band(s*s,p1)==(e1,2) and band(s*s,p2)==(e2,2)
                        assert s%6==3 and s>3 and s%d1==d1-1
                        row1=(p1,d1,e1,p2,d2,e2,T,W,s,row(s,p2)[0])
                        (fixed_actual if fixed else actual).append(row1)
    for s,p1,p2 in ((81,3203,2459),(111,4211,4139),(117,4787,5051),
                    (159,8699,8747),(165,9467,9371),(225,17891,16979)):
        assert q3(s*s) and row(s,p1)==(1,0) and row(s,p2)[1]==1
        dense_packet(s,p1)
        dense_packet(s,p2)
    assert actual and fixed_actual and any(z[7]<6*z[1]*z[4] for z in actual)
    assert all(counts[i]>0 for i in range(5)),counts
    print("progression tests, moving/fixed",attempts, "exclusion events",counts)
    print("strict-Q3 certified rank-two windows, moving/fixed",len(actual),len(fixed_actual))
    print("moving anchor:",next(z for z in actual if z[7]<6*z[1]*z[4]))
    print("fixed anchor:",fixed_actual[0])


if __name__=="__main__":
    main()
