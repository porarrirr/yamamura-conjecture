"""Exact fourth-band and general fixed-offset norm checks; Python 3.13.
Run with --full for optional SymPy independent resultants.
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import lcm, gcd


def prime(n):
    assert n < 2**64
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p == 0: return n == p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True


def chi(a,p):
    a=pow(a%p,(p-1)//2,p)
    return -1 if a==p-1 else a

# Q(X)=X^3+4X^2+18X+108; beta=3 alpha.
def mul(a,b,p):
    a0,a1,a2=a; b0,b1,b2=b
    c0=a0*b0; c1=a0*b1+a1*b0; c2=a0*b2+a1*b1+a2*b0
    c3=a1*b2+a2*b1; c4=a2*b2
    c1-=108*c4; c2-=18*c4; c3-=4*c4
    return ((c0-108*c3)%p,(c1-18*c3)%p,(c2-4*c3)%p)


def power(a,e,p):
    z=(1,0,0)
    while e:
        if e&1: z=mul(z,a,p)
        a=mul(a,a,p); e//=2
    return z


def norm(a,p):
    a0,a1,a2=a
    b0,b1,b2=mul(a,(0,1,0),p)
    c0,c1,c2=mul(a,(0,0,1),p)
    return (a0*(b1*c2-b2*c1)-b0*(a1*c2-a2*c1)+c0*(a1*b2-a2*b1))%p


def local(n,p,e=1):
    q=p**e; k=n-4*q
    assert p>5 and 0<=k<q and n%2==1
    # beta_i^q = beta_sigma^e(i); evaluate in the cubic algebra.
    z=mul(power((0,1,0),k,p),power(power((0,1,0),q,p),4,p),p)
    r=norm(((z[0]-pow(3,k+4,p))%p,z[1],z[2]),p)
    return chi(-r,p)


def direct(n,p):
    # Independent quotient in alpha, not beta, using direct exponent n.
    inv3=pow(3,-1,p); A=4*inv3%p; B=2; C=4
    def mm(a,b):
        c=[0]*5
        for i in range(3):
            for j in range(3): c[i+j]=(c[i+j]+a[i]*b[j])%p
        for j in (4,3):
            for i,t in enumerate((C,B,A)): c[j-3+i]=(c[j-3+i]-c[j]*t)%p
        return tuple(c[:3])
    z=(1,0,0); a=(0,1,0); k=n
    while k:
        if k&1:z=mm(z,a)
        a=mm(a,a); k//=2
    z=((z[0]-1)%p,z[1],z[2]); b=mm(z,(0,1,0)); c=mm(z,(0,0,1))
    det=(z[0]*(b[1]*c[2]-b[2]*c[1])-b[0]*(z[1]*c[2]-z[2]*c[1])+c[0]*(z[1]*b[2]-z[2]*b[1]))%p
    return chi(-3*det,p) # denominator -25/3, square factor 25


@lru_cache(None)
def exceptional(m,k):
    import sympy as sp
    x,y=sp.symbols('x y'); d=m-1; L=lcm(*range(1,m+1))//m
    Q=sum((m*L**(m-i)//i)*x**(i-1) for i in range(1,m+1))
    assert sp.Poly(Q,x).LC()==1
    diag=sp.rem(x**(k+m)-L**(k+m),Q,x)
    # Reduce in each variable to avoid large-degree resultant sign ambiguities.
    inner=sp.resultant(Q.subs(x,y),sp.rem(x**k*y**m-L**(k+m),Q.subs(x,y),y),y)
    all_norm=int(sp.resultant(Q,sp.rem(inner,Q,x),x))
    diag_norm=int(sp.resultant(Q,diag,x))
    # Only nonzeroness/divisibility and absolute values are used.
    assert diag_norm and all_norm and all_norm%diag_norm==0
    off=all_norm//diag_norm
    assert abs(diag_norm)<=(2*L)**((k+m)*d)*2**d
    assert abs(off)<=(2*L)**((k+m)*d*(d-1))*2**(d*(d-1))
    return abs(diag_norm),abs(off)


def full_resultant(n,p,e):
    import sympy as sp
    x=sp.Symbol('x'); q=p**e
    gg=sp.Poly.from_dict({(i,):1 for i in range(n)},x,modulus=p)
    aa=sp.Poly.from_dict({(i*q,):pow(i,-1,p) for i in range(1,n//q+1)},x,modulus=p)
    return chi(int(gg.resultant(aa)),p)


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--max-root',type=int,default=20001);ap.add_argument('--full',action='store_true');args=ap.parse_args()
    counts=Counter(); misses=[]; maxk=(0,0,0); maxtrials=(0,0); checks=0; full=0; zeros=[]
    for s in range(7,args.max_root+1,2):
        n=s*s; p=n//4
        if p%2==0:p-=1
        trials=0
        while p>max(5,n//5):
            if prime(p):
                k=n-4*p
                assert k%8==5 and 0<k<p
                z=local(n,p); trials+=1; counts[z]+=1
                if s<=101 or s%997==0 or z==0:
                    assert z==direct(n,p),(n,p,z);checks+=1
                if z==0:
                    zeros.append((s,p,k))
                    # independent group-order obstruction
                    assert gcd(n,(k+4)*(k*k-16)*(k**3+64))>1
                if z==-1:
                    maxk=max(maxk,(k,s,p));maxtrials=max(maxtrials,(trials,s));break
            p-=2
        else:misses.append(s)
    print('square roots',len(range(7,args.max_root+1,2)),'misses',misses[:50],'total misses',len(misses),'trials',sum(counts.values()),'counts',sorted(counts.items()),'max k',maxk,'max trials',maxtrials,'independent quotient checks',checks,'singular trials',zeros[:30],flush=True)
    # Exhaustive fourth-band comparisons for small squares, plus p-power bands.
    control=0
    for s in range(7,62,2):
        n=s*s
        for p in range(max(7,n//5+1),n//4+1):
            if prime(p):
                z=local(n,p);assert z==direct(n,p);control+=1
                if args.full and n<=225:
                    assert z==full_resultant(n,p,1);full+=1
    powers=0
    for p in (7,11,13,17,19,23,29,31):
        for e in (2,3,4):
            q=p**e
            for k in (1,3,5,7,13):
                n=4*q+k
                if k>=q or k%p==0:continue
                assert local(n,p,e)==direct(n,p);powers+=1
    print('exhaustive comparisons',control,'prime-power checks',powers,'full resultants',full,flush=True)
    primepower_checks=0; pp_zeros=[]
    for ell in (5,7,11,13,17,19,23,29,31):
        for a in (2,3,4,5):
            n=ell**a
            for p in range(11,401):
                if p==ell or not prime(p):continue
                q=p; e=1
                while q*p<=n:q*=p;e+=1
                if not 4*q<=n<5*q:continue
                z=local(n,p,e);assert z==direct(n,p);primepower_checks+=1
                if z==0:
                    k=n-4*q;assert (k+4)%ell==0 and (p-1)%ell==0
                    pp_zeros.append((ell,a,p,e,k))
    print('primepower fourth band controls',primepower_checks,'singular cases',pp_zeros,flush=True)
    if args.full:
        # Fixed-offset integer norms for m=2..5, including all singular controls.
        normchecks=0; singular=0
        for m in range(2,6):
            for k in (1,3,5,7,9,13):
                a,b=exceptional(m,k);normchecks+=1
                for p in range(max(m+2,k+1),200):
                    if not prime(p):continue
                    import sympy as sp
                    x=sp.Symbol('x'); H=sp.Poly.from_dict({(i-1,):pow(i,-1,p) for i in range(1,m+1)},x,modulus=p)
                    # skip alpha=1; compare gcd with X^n-1 in quotient
                    if H.eval(1)%p==0:continue
                    def pm(a,b):return (a*b).rem(H)
                    v=sp.Poly(1,x,modulus=p);w=sp.Poly(x,x,modulus=p);n=m*p+k
                    while n:
                        if n&1:v=pm(v,w)
                        w=pm(w,w);n//=2
                    if H.gcd(v-sp.Poly(1,x,modulus=p)).degree()>0:
                        singular+=1;assert a*b%p==0,(m,k,p)
        print('integer norm pairs',normchecks,'singular norm divisibility checks',singular,flush=True)

if __name__=='__main__':main()
