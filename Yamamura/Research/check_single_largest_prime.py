"""Exact search for the a=1 exceptional condition in PR #141.
Pure Python; deterministic trial division, modular powers, no huge cyclotomic values.
"""
from math import isqrt
from collections import Counter
import sys

def factors(n):
    out=[]
    for q in range(2,isqrt(n)+1):
        if n%q==0:
            out.append(q)
            while n%q==0: n//=q
        if q*q>n: break
    if n>1: out.append(n)
    return out

def prime(n):
    return n>=2 and factors(n)==[n]

def witness(t,p,max_d=27,eps=1):
    for d in range(1,max_d+1):
        for sign in (-1,1):
            k=d if sign==-1 else 2*d
            if (p-eps)%k: continue
            a=(pow(2,d,p)+sign)%p
            if not a or pow(a,(p-1)//2,p)!=p-1: continue
            M=(1<<d)+sign
            for q in factors(M):
                if q!=p and pow(p,(q-1)//2,q)==q-1:
                    assert q not in factors(t)
                    assert pow(2,p-eps,q)==1
                    f=q-1
                    for r in factors(f):
                        while f%r==0 and pow(2,f//r,q)==1: f//=r
                    assert f not in (2*t*t,2*t*t*p)
                    assert prime(q)
                    return d,sign,q
            raise AssertionError('Jacobi witness not recovered')
    return None

def direct_cyclotomic_mod(t,p,q):
    # Mobius product at 2, evaluated independently via q-adic unit cancellation.
    terms=[(1,1)]
    for r in factors(t*p): terms += [(d*r,-mu) for d,mu in terms[:]]
    n=(t*p)**2; valuation=0; unit=1
    for d,mu in terms:
        e=n//d; mod=q; v=0
        while True:
            a=(pow(2,e,mod)+1)%mod
            if a: break
            mod*=q; v+=1
        u=(a//(q**v))%q
        assert u
        valuation+=mu*v
        unit=unit*(u if mu==1 else pow(u,-1,q))%q
    assert valuation==0
    return unit

def main(limit):
    tested=0; found=0; failures=[]; distribution=Counter(); maxq=0; reverse=0
    for t in range(3,isqrt((limit-1)//8)+1,2):
        ts=t*t; step=8*ts; fac=factors(t)
        for p in range(1+step,limit+1,step):
            tested+=1
            if pow(2,ts,p)!=p-1 or not prime(p): continue
            if any(pow(2,ts//q,p)==p-1 for q in fac): continue
            found+=1
            w=witness(t,p)
            if w is None: failures.append((t,p)); continue
            distribution[w[:2]]+=1; maxq=max(maxq,w[2])
            assert direct_cyclotomic_mod(t,p,w[2])==1
            z=witness(t,p,eps=-1)
            if z:
                reverse+=1; D=t*t
                for r in fac: D=D//r*(r-1)
                assert direct_cyclotomic_mod(t,p,z[2])==pow(2,D,z[2])
    print(f'limit={limit}, progression pairs={tested}, candidates={found}, closed={found-len(failures)}, max witness prime={maxq}')
    print('witness counts:',sorted(distribution.items()))
    print('unresolved:',failures, 'reverse-direction controls:',reverse)
    assert not failures, 'unresolved candidate(s) at this limit'
    if limit==10**9: assert (tested,found)==(29204401,299)

if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 10**9)
