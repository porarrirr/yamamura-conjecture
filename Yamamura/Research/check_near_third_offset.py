"""Replay near-third witnesses; Python 3.13, optional SymPy for full controls."""
import argparse
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def constants(k):
    assert k >= 6 and k % 2 == 0
    u = [2, -3]
    while len(u) <= k+3:
        u.append(-3*u[-1]-12*u[-2])
    return (11*(2**(k+3)+6**(k+3)-u[k+3]),
            11*(2**(k-3)*(3**(k+3)+1)-27*u[k-3]))

def chi(a,p):
    t=pow(a%p,(p-1)//2,p)
    return -1 if t==p-1 else t

def prime(n):
    assert n < 2**64
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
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

def offset(n,p):
    k=n-3*p
    a,b=constants(k)
    assert p>13 and 0<k<p
    return chi(a if chi(-39,p)==1 else b,p)

def direct_quadratic(n,p):
    # Quotient F_p[X]/(X^2+3X/2+3); independently power X to n.
    half=pow(2,-1,p); t=(-3*half)%p
    def mul(a,b):
        c=a[1]*b[1]
        return ((a[0]*b[0]-3*c)%p,(a[0]*b[1]+a[1]*b[0]+t*c)%p)
    a=(1,0); b=(0,1); e=n
    while e:
        if e&1: a=mul(a,b)
        b=mul(b,b); e//=2
    a0=(a[0]-1)%p; a1=a[1]
    norm=(a0*a0+t*a0*a1+3*a1*a1)%p
    return chi(norm*2*pow(11,-1,p),p)

def full_resultant(n,p):
    import sympy as sp
    x=sp.Symbol('x')
    # Reduce p F_n coefficientwise, including the full degree-n G_n.
    aa=sp.Poly.from_dict({(i,):pow(i//p,-1,p) for i in range(p,n+1,p)},x,modulus=p)
    gg=sp.Poly.from_dict({(i,):1 for i in range(n)},x,modulus=p)
    return chi(int(gg.resultant(aa)),p)

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--max-root',type=int,default=20001); ap.add_argument('--full',action='store_true'); args=ap.parse_args()
    counts=Counter(); maxk=(0,0,0); maxtrials=(0,0); misses=[]; controls=0; full=0
    for s in range(9,args.max_root+1,2):
        n=s*s; p=n//3
        if p%2==0: p-=1
        trials=0
        while p>max(13,n//4):
            if prime(p):
                k=n-3*p
                assert k>=6 and k%2==0 and k<p
                a,b=constants(k); assert (a%8,b%8)==(5,7)
                z=offset(n,p); trials+=1
                counts[('split' if chi(-39,p)==1 else 'inert',z)]+=1
                if s<=101 or s%997==0 or z==0:
                    assert z==direct_quadratic(n,p),(s,p,z)
                    controls+=1
                if args.full and n<=625:
                    assert z==full_resultant(n,p),(s,p,z)
                    full+=1
                if z==-1:
                    maxk=max(maxk,(k,s,p)); maxtrials=max(maxtrials,(trials,s)); break
            p-=2
        else: misses.append(s)
    print('roots',len(range(9,args.max_root+1,2)),'misses',misses[:50], 'total_misses',len(misses))
    print('prime_trials',sum(counts.values()),'counts',sorted(counts.items()))
    print('max_success_offset',maxk,'max_success_trials',maxtrials,'quadratic_controls',controls,'full_controls',full)
    # Additional independent controls for every eligible prime for small roots.
    extra=0; zeros=[]
    for s in range(9,61,2):
        n=s*s
        for p in range(max(17,n//4+1),n//3+1):
            if prime(p):
                z=offset(n,p); assert z==direct_quadratic(n,p)
                if z==0: zeros.append((s,p))
                extra+=1
    print('exhaustive_small_band_controls',extra,'zeros',zeros)
if __name__=='__main__': main()
