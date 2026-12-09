import sys
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import isqrt


def primes_up_to(n):
    s = bytearray(b'\1')*(n+1)
    s[:2] = b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:
            s[p*p::p] = b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]


def odd_order(p,q):
    t=q-1
    while t%2==0: t//=2
    return pow(p,t,q)==1


def harmonic_nodes(p,limit):
    # Fixed denominator scale p**h. Store only H_j with v_p(H_j)>=1.
    scale=1
    while scale*p<=limit: scale*=p
    mod=scale*p*p
    out={}; v=0
    for k in range(1,limit+1):
        u=k; power=1
        while u%p==0: u//=p; power*=p
        v=(v+(scale//power)*pow(u,-1,mod))%mod
        if v%(scale*p)==0: out[k]=v//scale
    return out


def witness(n,ps):
    for p in ps:
        if p<5 or p>n or n%p==0: continue
        Q=p
        while Q*p<=n: Q*=p
        b=n//Q
        if b==1: u=n%p
        elif b==2: u=n*(pow(2,n,p)+1)*pow(3,-1,p)%p
        else: continue
        if pow(u,(p-1)//2,p)==p-1: return p,b
    return None


def run(N):
    ps=primes_up_to(N//3)
    pp=[]
    for p in ps:
        if p==2: continue
        r=p; a=1
        while r<=N//3:
            pp.append((r,p,a)); r*=p*p; a+=2
    pp.sort(); values=[x[0] for x in pp]
    R=isqrt(N); hs=[Fraction(0)]
    for r in range(1,R+1): hs.append(hs[-1]+Fraction(1,r))
    cache={}; stats=Counter(); failures=[]; no_orientation=[]; witness_ps=[p for p in ps if p<=10000]
    for i,(r,p,a) in enumerate(pp):
        if r>R: break
        for j in range(i+1,bisect_right(values,N//r)):
            s,q,b=pp[j]
            if p==q: continue
            n=r*s
            if n%4!=1: continue
            stats['hard_pairs']+=1
            small=not odd_order(p,q); large=not odd_order(q,p)
            if not (small or large):
                stats['no_orientation']+=1
                w=witness(n,witness_ps)
                if w: stats['no_orientation_band_witness']+=1
                else: no_orientation.append(n)
                continue
            stats['eligible']+=1
            if small:
                if p not in cache: cache[p]=harmonic_nodes(p,N//p)
                h=cache[p].get(s)
                # If not a node, v_p(H_s)<=0. Otherwise h=H_s mod p².
                if h is None or (h!=(-p)%(p*p) if a==1 else h!=0):
                    stats['small_witness']+=1; continue
            if large:
                f=hs[r]; A=f.numerator; B=f.denominator
                if A%q!=0 or ((A+q*B)%(q*q)!=0 if b==1 else A%(q*q)!=0):
                    stats['large_witness']+=1; continue
            stats['oriented_exceptions']+=1
            w=witness(n,witness_ps); failures.append((n,p,a,q,b,w))
            if w: stats['oriented_exception_band_witness']+=1
    print('N',N,dict(stats)); print('oriented exceptions',failures); print('unresolved without orientation',len(no_orientation),no_orientation[:30])
    # Compare scaled residues to independently computed exact rational sums.
    for p in [3,5,7,11,13,17,19,23,31,83,127]:
        nodes=harmonic_nodes(p,3*p); h=Fraction(0)
        for m in range(1,3*p+1):
            h+=Fraction(1,m)
            expected=(h.numerator*pow(h.denominator,-1,p*p))%(p*p) if h.numerator%p==0 else None
            assert nodes.get(m)==expected,(p,m,nodes.get(m),expected)
    assert stats['eligible']==stats['small_witness']+stats['large_witness']+stats['oriented_exceptions']
    return stats

if __name__=='__main__': run(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)
