"""Exact Euler factors and actual growing-forbidden-rank anchors."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod
from flint import fmpz
from sympy import factorint, n_order, primerange, sqrt_mod

def zero_period(d):
    z=1
    for ell,k in factorint(d).items():
        z*=int(ell)**((int(k)+1)//2)
    return z


def square_basis(d,i):
    u,v=(d,0),(-i,1)
    while v!=(0,0):
        a,b=u
        c,e=v
        den=c*c+e*e
        q=round_nearest(a*c+b*e,den)
        r=round_nearest(b*c-a*e,den)
        u,v=v,(a-q*c+r*e,b-q*e-r*c)
    a,b=u
    assert a and b and gcd(a,b)==1 and a*a+b*b==d and (b-i*a)%d==0
    return a,b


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



def checked_factors(n):
    F={int(p):int(a) for p,a in factorint(n).items()}
    assert prod(p**a for p,a in F.items())==n
    assert all(fmpz(p).is_prime() for p in F)
    return F


def euler_controls():
    count=0
    for p0 in primerange(3,2000):
        p=int(p0)
        f=Fraction(p-1,p-2)
        r=2 if p%4==3 else 1
        assert Fraction(p,p-r)==Fraction(p,p-1)*(f if r==2 else 1)
        if p%4==1:
            a=f-1
            # Exact inverse of (1+a*z)/(1-z) through degree 8.
            inv=[Fraction(1)]+[-f*(-a)**(j-1) for j in range(1,9)]
            assert all(sum(inv[j-l]*(1 if l==0 else f) for l in range(j+1))==0
                       for j in range(1,9))
            assert 1+f*Fraction(1,p-1)==f
        count+=1
    return count


def detector_pool(B):
    ls=list(map(int,primerange(3,B+1)))
    K=prod(ls)
    # p = -1 mod K and 3 mod 8, in one primitive shifted-Gaussian class.
    u=(-1+K*((4*pow(K,-1,8))%8))%(8*K)
    X=8*K*10000+u
    out=[]
    for p in range(X,X+8*K*4000,8*K):
        if not fmpz(p).is_prime():
            continue
        H=(p-1)//2
        F=checked_factors(H)
        if any(l%4!=1 for l in F):
            continue
        assert p%8==3 and p%K==K-1 and gcd(K,H)==1
        d=int(n_order(-2,p))
        assert pow(-2,d,p)==1 and all(pow(-2,d//l,p)!=1 for l in checked_factors(d))
        assert all(pow(l,(p-1)//2,p)==1 for l in ls)
        out.append((p,d,H))
        if len(out)==14:
            break
    return K,out


def first_anchor(B):
    K,pool=detector_pool(B)
    common=Counter()
    nChecks=0
    for j,(p1,d1,H1) in enumerate(pool):
        for p2,d2,H2 in pool[j+1:]:
            if gcd(H1,H2)>1 or not p2<2*p1:
                continue
            i=int(sqrt_mod(-1,d2))
            basis=square_basis(d2,i)
            for e in range(4,64):
                L,U=2*p2**e,3*p1**e
                if L>=U:
                    break
                for k in (L.bit_length()-1,(U-1).bit_length()-1):
                    ll,uu=max(L,3*2**(k-1)),min(U,7*2**(k-2))
                    if ll>=uu:
                        continue
                    T=isqrt(ll-1)+1
                    W,s=cert(T,6,3,p1,d1,p2,d2,i,basis,False,common)
                    nChecks+=1
                    if (T+W)**2>=uu:
                        continue
                    assert s%6==3 and s>3 and s%d1==d1-1 and q3(s*s)
                    assert band(s*s,p1)==band(s*s,p2)==(e,2)
                    assert row(s,p1)==(1,0) and row(s,p2)[1]==1
                    print("cutoff, modulus, anchor root, probes, orders, depth",B,K,s,p1,p2,d1,d2,e)
                    return B,K,s,p1,p2,e,T,W,nChecks
    raise AssertionError(("no rank-two anchor",B,pool))


def main():
    print("Euler/series identities on odd primes",euler_controls())
    for b in (7,11,17,23,29,31,37):
        assert first_anchor(b)[0]==b


if __name__=="__main__":
    main()
