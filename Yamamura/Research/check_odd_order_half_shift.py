"""Exact checks for the odd-order half-shift candidate; Python 3 + SymPy."""
import math
import sys
import sympy as sp


def jac(a,b):
    return int(sp.jacobi_symbol(a,b))


def cyclo(r):
    a,b=1,1
    for d in sp.divisors(r):
        m=int(sp.mobius(r//d))
        if m==1: a*=2**int(d)-1
        elif m==-1: b*=2**int(d)-1
    assert a%b==0
    return a//b


def is_hard(n):
    q=1<<(n.bit_length()-1)
    return 6*q<=4*n<7*q


def band_hits(S,P):
    hits={-1:set(),1:set()}
    samples={-1:[],1:[]}
    for p0 in sp.primerange(7,P+1):
        p=int(p0); d=int(sp.n_order(2,p))
        if d%2==0 or d<=1: continue
        for eps in (-1,1):
            n0=(-eps*pow(2,-1,d))%d
            if pow(3*(pow(2,n0,p)+1)%p,(p-1)//2,p)!=p-1: continue
            rr=sp.sqrt_mod(n0,d,all_roots=True)
            if not rr: continue
            pe=p; e=1
            while 2*pe<=S*S:
                lo=math.isqrt(2*pe-1)+1
                hi=min(S,math.isqrt(3*pe-1))
                for r0 in rr:
                    r=int(r0)
                    start=lo+(r-lo)%d
                    if start%2==0: start+=d
                    for s in range(start,hi+1,2*d):
                        n=s*s
                        assert (2*n+eps)%d==0 and 2*pe<=n<3*pe
                        assert pow(3*(pow(2,n,p)+1)%p,(p-1)//2,p)==p-1
                        hits[eps].add(s)
                        if len(samples[eps])<12: samples[eps].append((s,p,e,d))
                pe*=p;e+=1
    return hits,samples


def main(S=100001,P=100000):
    checks=0
    for d in range(3,1002,2):
        B=2**d-1
        for eps in (-1,1):
            n=(-eps*pow(2,-1,d))%d
            if n%2==0:n+=d
            assert jac(3*(2**n+1),B)==(1 if d==3 else -1)
            checks+=1
    cchecks=0
    for r in range(5,302,2):
        if r%3!=0 and sp.mobius(r)!=0 or r%9==0 and r%27!=0 and sp.mobius(r//9)!=0:
            for eps in (-1,1):
                if eps==-1 and r%3==0:continue
                n=(-eps*pow(2,-1,r))%r
                assert jac(3*(2**n+1),cyclo(r))==-1,(r,eps)
                cchecks+=1
    factchecks=0
    for r in range(5,60,2):
        if not (r%3!=0 and sp.mobius(r)!=0 or r%9==0 and r%27!=0 and sp.mobius(r//9)!=0):continue
        fac=sp.factorint(cyclo(r))
        assert math.prod(int(p)**int(a) for p,a in fac.items())==cyclo(r)
        assert all(sp.isprime(p) for p in fac)
        bad=[]
        for p,a in fac.items():
            if sp.n_order(2,p)!=r:bad.append((int(p),int(a)))
        assert len(bad)<=1
        if bad:
            p,a=bad[0]
            assert a==1 and p==max(sp.factorint(r)) and sp.n_order(2,p)==r//p
        else:
            for eps in (-1,1):
                if eps==-1 and r%3==0:continue
                n=(-eps*pow(2,-1,r))%r
                assert any(a%2 and jac(3*(pow(2,n,p)+1),p)==-1 for p,a in fac.items())
        factchecks+=1
    hits,samples=band_hits(S,P)
    both=hits[-1]&hits[1]; union=hits[-1]|hits[1]
    hard={s for s in union if is_hard(s*s)}
    print('identity_checks',checks,'cyclotomic_checks',cchecks,'factorizations',factchecks)
    print('root_bound',S,'prime_bound',P,'minus',len(hits[-1]),'plus',len(hits[1]),'intersection',len(both),'union',len(union),'hard',len(hard))
    print('samples',samples)
    for s in range(3, min(S,1001)+1,2):
        n=s*s
        if is_hard(n) and s not in union and n//2<=P:
            print('first fully searched hard-quarter miss',s,n);break
    x=sp.Symbol('x'); exact=0
    for eps in (-1,1):
        for s,p,e,d in samples[eps]:
            n=s*s
            if n>1000:continue
            pe=p**e
            def coef(k):
                a=k;v=0
                while a%p==0:a//=p;v+=1
                return pow(p,e-v,p)*pow(a,-1,p)%p
            f=sp.Poly.from_dict({(k,):coef(k) for k in range(1,n+1)},x,modulus=p)
            g=sp.Poly.from_dict({(k,):1 for k in range(n)},x,modulus=p)
            z=int(g.resultant(f))%p
            assert z==pow(2,-(n-1),p)*(pow(2,n,p)+1)*pow(3,-1,p)%p
            assert pow(z,(p-1)//2,p)==p-1
            exact+=1
    print('full modular resultants',exact)


if __name__=='__main__':
    main(*(map(int,sys.argv[1:])))
